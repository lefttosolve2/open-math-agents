import OMAStatements.S_mo_372270
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Trace

noncomputable section
namespace M372270
open OMA.S_mo_372270 CategoryTheory CategoryTheory.Abelian Quiver
open Finset (univ mem_univ sum_eq_zero sum_eq_single)
open MulOpposite (op unop)
open Submodule (mapQ liftQ)
open LinearMap (ker range)
open Module (finrank evalEquiv)
open Fintype (card)
open AddMonoidHom (mk')
open Pi (single_eq_same single_eq_of_ne)
abbrev zX:=@Ext.{1}
abbrev zF:=@FiniteDimensional
abbrev zE:=@DecidableEq
abbrev zI:=@Fintype
abbrev zH:=@AddMonoidHom
abbrev zK:=@Submodule.mkQ
abbrev zR:=@Path
abbrev zN:=@Nonempty
abbrev zJ:=@inferInstance
open Finsupp (single)
open ModuleCat (ofHom)
alias z9:=congr_fun
alias y6:=Fin.ext_iff
alias y9:=Function.iterate_succ_apply'
alias x6:=Fintype.sum_equiv
alias x7:=Finset.sum_add_distrib
alias x9:=LinearMap.comp_apply
alias v3:=Function.iterate_add_apply
alias v4:=Finset.mem_insert
alias v5:=Nat.strong_induction_on
alias v6:=Fin.val_ne_of_ne
alias v7:=Function.comp_apply
abbrev v9:=IsQuiverOrientationOf
abbrev w3:=EnvelopingAlgebra
abbrev w4:=bimoduleGrade
abbrev w5:=iterGradeDual
abbrev w8:=@DecidableRel
abbrev y0:=@AddCommGroup
abbrev t4:=@Module
alias t5:=map_zero
alias t6:=if_neg
alias t7:=if_pos
alias t8:=zero_add
alias t9:=add_zero
alias s5:=map_add
alias s6:=map_sum
alias s7:=map_smul
alias s8:=dif_pos
alias s9:=dif_neg
alias r3:=map_neg
alias r4:=map_sub
alias r5:=single_eq_same
alias r6:=single_eq_of_ne
alias r7:=sum_eq_zero
alias r8:=sum_eq_single
alias r9:=Finset.sum_apply
alias q5:=Path.comp_toPath_eq_cons
alias q6:=Finset.sum_neg_distrib
alias q7:=Finset.sum_sub_distrib
alias q8:=Finset.mul_sum
alias q9:=Path.nil_comp

def dynkinCoxeterNumber(V:Type)[Quiver.{1} V]:ℕ:=open Classical in if hA:∃n,1<=n/\IsQuiverOrientationOf V (dynkinAdjA n) then Nat.find hA+1 else if hD:∃n,4<=n/\IsQuiverOrientationOf V (dynkinAdjD n) then 2*Nat.find hD-2 else if IsQuiverOrientationOf V (dynkinAdjE 6) then 12 else if IsQuiverOrientationOf V (dynkinAdjE 7) then 18 else if IsQuiverOrientationOf V (dynkinAdjE 8) then 30 else 0
def IsAcyclicQuiver(V:Type)[Quiver.{1} V]:Prop:=∀v:V,∀p:Path v v,p.length=0
abbrev QArrow(V:Type)[Quiver.{1} V]:Type 1:=Σu v:V,u⟶v
abbrev zD(V:Type)[Quiver.{1} V]:=∀u v:V,Finite (Path u v)
abbrev zA(V:Type)[Quiver.{1} V]:=∀u v:V,Fintype (u⟶v)
abbrev zB(V:Type)[Quiver.{1} V]:=∀u v:V,Fintype (Path u v)
abbrev zG(V:Type)[Quiver.{1} V]:=∀u v:V,DecidableEq (Path u v)
lemma zC{α M}[AddCommMonoid M]{s:Finset α}{f g:α->M}(h:∀x∈s,f x=g x):s.sum f=s.sum g:=Finset.sum_congr rfl h
lemma z1{α}{β:α->Sort*}{f g:∀a,β a}(h:∀a,f a=g a):f=g:=funext h
lemma z2{α}{β:α->Sort*}{γ:∀a,β a->Sort*}{f g:∀a b,γ a b}(h:∀a b,f a b=g a b):f=g:=funext fun a=>funext (h a)
lemma z3{α}{β:α->Sort*}{γ:∀a,β a->Sort*}{δ:∀a b,γ a b->Sort*}{f g:∀a b c,δ a b c}(h:∀a b c,f a b c=g a b c):f=g:=funext fun a=>funext fun b=>funext (h a b)
lemma z4{α}{β:α->Sort*}{γ:∀a,β a->Sort*}{δ:∀a b,γ a b->Sort*}{ε:∀a b c,δ a b c->Sort*}{f g:∀a b c d,ε a b c d}(h:∀a b c d,f a b c d=g a b c d):f=g:=funext fun a=>funext fun b=>funext fun c=>funext (h a b c)
lemma zP{α β}{a c:α}{b d:β}(h:a=c)(k:b=d):(a,b)=(c,d):=Prod.ext h k
alias ⟨nv,nw⟩:=LinearMap.mem_range
alias ⟨nx,ny⟩:=LinearMap.mem_ker
alias ⟨_,nz⟩:=LinearMap.ker_eq_bot
alias ⟨_,nB⟩:=LinearMap.range_eq_top
alias ⟨_,nC⟩:=Function.bijective_iff_has_inverse
alias ⟨_,nE⟩:=Fintype.card_pos_iff
alias ⟨nF,_⟩:=ModuleCat.hom_ext_iff
alias ⟨nG,_⟩:=Module.finrank_zero_iff
alias ⟨nH,nI⟩:=Finset.mem_filter
alias ⟨nJ,nK⟩:=sub_eq_zero
alias ⟨nL,_⟩:=Nat.lt_succ_iff
alias nM:=LinearMap.ext
alias z5:=congr_arg
alias z6:=congr_arg₂
alias z7:=LinearMap.congr_fun
alias z8:=sum_eq_zero
alias nN:=LinearMap.comp_apply
alias nO:=LinearMap.add_apply
alias nP:=LinearMap.zero_apply
alias nQ:=LinearMap.id_apply
alias nR:=LinearMap.sub_apply
alias nS:=LinearMap.neg_apply
alias nT:=LinearMap.smul_apply
alias nU:=LinearEquiv.ofBijective
alias nV:=LinearEquiv.apply_symm_apply
alias nW:=Submodule.Quotient.mk_eq_zero
alias nX:=Submodule.Quotient.eq
alias nY:=Submodule.Quotient.mk_surjective
alias nZ:=Quotient.ind'
alias o0:=Quotient.ind₂'
alias o1:=Finset.sum_add_distrib
alias o2:=Fin.ext_iff
alias o3:=Equiv.sum_comp
alias o4:=Fintype.sum_prod_type
alias o5:=Fintype.sum_sum_type
alias o6:=Finset.mul_sum
alias o7:=Finset.sum_mul
alias o8:=Finset.sum_comm
alias o9:=Finset.sum_sub_distrib
alias oa:=Finset.sum_neg_distrib
alias oc:=Finset.smul_sum
alias od:=Finset.card_univ
alias oe:=Finset.mem_image
alias og:=Fintype.card_fin
alias oh:=Fintype.card_congr
alias oi:=Function.bijective_id
alias oj:=Module.finrank_zero_of_subsingleton
alias ok:=ModuleCat.hom_ext
alias ol:=MulOpposite.op_add
alias om:=MulOpposite.op_mul
alias oo:=MulOpposite.op_zero
alias oq:=Subtype.ext
alias os:=Pi.single_eq_of_ne'
alias ot:=Fin.ext
alias ou:=Classical.byContradiction
alias ov:=add_sub_cancel_right
alias ow:=add_sub_cancel_left
alias ox:=sub_add_cancel
alias oy:=add_neg_cancel
alias oz:=neg_add_cancel
alias oA:=Function.iterate_succ_apply'
alias oB:=Submodule.mkQ_surjective
alias oC:=Relation.EqvGen.trans
alias oD:=Relation.EqvGen.rel
alias oE:=Relation.EqvGen.symm
alias oF:=Relation.EqvGen.refl
alias oG:=AddMonoidHom.mk'_apply
alias oH:=Pi.add_apply
alias oI:=Pi.smul_apply
alias oJ:=Pi.zero_apply
abbrev oK:=@Function.Exact
abbrev oL:=@Function.Surjective
abbrev oM:=@Function.Injective
abbrev oN:=@Function.Bijective
abbrev oO:=dynkinCoxeterNumber
abbrev oP:=IsAcyclicQuiver
abbrev oQ:=regularRightEnv
abbrev oR:=bimoduleGrade
abbrev oS:=extDualModule
abbrev oT:=iterGradeDual
abbrev oU:=dynkinAdjA
abbrev oV:=dynkinAdjD
abbrev oW:=dynkinAdjE
abbrev oX:=QArrow
alias oY:=Finset.sum_singleton
alias oZ:=Finset.sum_pair
alias p2:=Finset.sum_insert
alias p3:=Finset.sum_const_zero
alias p4:=Fintype.sum_sigma
alias p5:=Fintype.ofFinite
alias p6:=Limits.comp_zero
alias p7:=Algebra.commutes
alias p8:=Algebra.smul_def
alias p9:=smul_mul_assoc
alias pb:=smul_eq_mul
alias pd:=sub_eq_add_neg
alias pe:=ExtDualSpace.mk
abbrev pf:=PathAlgebra
abbrev pg:=QuiverPath
abbrev ph:=IsQuiverOrientationOf
abbrev pj:=IsDynkinQuiver
section
variable {V:Type}[Quiver.{1} V]
def cG {u:V}:∀{v:V}(p:zR u v) (k:ℕ),k<=p.length->
  Σ w:V,{q:zR u w // q.length=k}×{r:zR w v // r.length=p.length-k}
 | _,.nil,k,hk=>⟨u,⟨.nil,(Nat.eq_zero_of_le_zero hk).symm⟩,⟨.nil,(Nat.zero_sub k).symm⟩⟩
 | v,.cons p e,k,hk=>
  if h:k<=p.length then
   let s:=cG p k h;⟨s.1,s.2.1,⟨s.2.2.1.cons e,by have:=s.2.2.2;simp;omega⟩⟩
  else ⟨v,⟨p.cons e,by simp at hk ⊢;omega⟩,⟨.nil,by simp at hk ⊢;omega⟩⟩
lemma gM [Finite V][∀u v:V,Finite (u⟶v)]
  (k:oP V) (u v:V):Finite (zR u v):=by
 cases nonempty_fintype V
 have h0 (a b:V):Finite {p:zR a b // p.length<=0}:=
  .of_injective (λ_=>()) λ⟨p,hp⟩ ⟨q,hq⟩ _=>by cases p <;> cases q <;> first | rfl | simp at hp hq
 have hL (L:ℕ):∀a b:V,Finite {p:zR a b // p.length<=L}:=by
  induction L with
  | zero=>exact h0
  | succ L ih=>exact λa b=>
   have:=λw=>ih a w;have:=h0 a b
   let F:{p:zR a b // p.length<=0} ⊕
     (Σ w,{q:zR a w // q.length<=L}×(w⟶b))->
     {p:zR a b // p.length<=L+1}
    | .inl ⟨p,h⟩=>⟨p,by omega⟩ | .inr ⟨_,q,e⟩=>⟨q.1.cons e,by have:=q.2;simp;omega⟩
   Finite.of_surjective F λ⟨p,h⟩=>by cases p with
    | nil=>exact⟨.inl ⟨.nil,le_rfl⟩,rfl⟩
    | cons q e=>exact⟨.inr ⟨_,⟨q,by simpa using h⟩,e⟩,rfl⟩
 have:=hL (card V) u v
 have a0 (p:zR u v):p.length<=card V:=
  le_of_lt<|ou λhg=>by
   obtain⟨i,j,a3,he⟩:=Fintype.exists_ne_map_eq_of_card_lt
    (λi:Fin (p.length+1)=>(cG p i.1 (nL i.2)).1) (by simp;omega)
   have pfxEq {y1 Q2:V}{p1:zR u y1}{W9:zR u Q2}
     (hp:(⟨y1,p1⟩: Σ y,zR u y)=⟨Q2,W9⟩) {c} (h₁ h₂):
     (cG p1 c h₁).1=(cG W9 c h₂).1:=by cases hp;rfl
   have pfxI:∀{x}(r:zR u x) {c d} (hc:c<=d) (hd:d<=r.length) (h'),
     (cG (cG r d hd).2.1.1 c h').1=(cG r c (hc.trans hd)).1:=by
    intro _ r;induction r with
    | nil=>intro _ _ _ _ _;rfl
    | cons r e ih=>
     intro c d hc hd h'
     by_cases h1:d<=r.length
     ·
      refine(pfxEq (Q2:=(cG r d h1).1) (W9:=(cG r d h1).2.1.1)
       (by dsimp only[cG];rw[dif_pos h1]) h'
       (by rw[(cG r d h1).2.1.2];exact hc)).trans ((ih hc h1 _).trans ?_)
      dsimp only[cG];rw[dif_pos (hc.trans h1)]
     · exact pfxEq (W9:=r.cons e) (by dsimp only[cG];rw[dif_neg h1]) h' (hc.trans hd)
   have ad {x y:V} (hx:x=y) (r:zR x y):r.length=0:=by subst hx;exact k x r
   have kl (a b:Fin (p.length+1)) (h:a.1<b.1)
     (e:(cG p a.1 (nL a.2)).1=
      (cG p b.1 (nL b.2)).1):False:=by
    let sb:=cG p b.1 (nL b.2)
    let sa:=cG sb.2.1.1 a.1 (by rw[sb.2.1.2];omega)
    have h0:sa.2.2.1.length=0:=ad ((pfxI p h.le _ _).trans e) sa.2.2.1
    have h2:sb.2.1.1.length=b.1:=sb.2.1.2
    have h3:sa.2.2.1.length=sb.2.1.1.length-a.1:=sa.2.2.2
    omega
   exact(lt_or_gt_of_ne (v6 a3)).elim (kl i j · he) (kl j i · he.symm)
 exact .of_injective (λp:zR u v=>(⟨p,a0 p⟩:{q:_ // q.length<=card V})) λ_ _=>z5 Subtype.val
end
section
open CategoryTheory
open scoped BigOperators
variable {K:Type}[Field K]
lemma cM {R:Type 1}[Ring R]{A B C:ModuleCat.{1} R}
  (f:A⟶B) (g:B⟶C) (c:f≫g=0) (hf:oM f.hom)
  (hex:oK f.hom g.hom) (hg:oL g.hom):
  (ShortComplex.mk f g c).ShortExact where
 exact:=(ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
  (ShortComplex.mk f g c)).mpr hex
 mono_f:=(ModuleCat.mono_iff_injective f).mpr hf
 epi_g:=(ModuleCat.epi_iff_surjective g).mpr hg
lemma aE{ι M:Type*}[zI ι][AddCommMonoid M](a:ι)(f:ι->M)(h:∀b,b≠a->f b=0):∑b,f b=f a:=r8 a (λb _=>h b) λk=>(k (mem_univ a)).elim
lemma ns{R:Type 1}[Ring R]{A B:ModuleCat.{1} R}{f g:A⟶B}(h:f=g)(x:A):f.hom x=g.hom x:=z5 (·.hom x) h
lemma dual_factor_of_ker {U W:Type 1}[y0 U][t4 K U]
  [y0 W][t4 K W] (f:U→ₗ[K]W) (α:U→ₗ[K]K)
  (h:∀u,f u=0->α u=0):∃ β:W→ₗ[K]K,β.comp f=α:=by
 let l:=liftQ (ker f) α h
 obtain⟨β,c⟩:=(l.comp f.quotKerEquivRange.symm.toLinearMap).exists_extend
 exact⟨β,nM λu=>(z7 c ⟨f u,u,rfl⟩).trans<|z5 l (f.quotKerEquivRange.symm_apply_apply (Submodule.Quotient.mk u))⟩
def l7{C:Type 2}[Category.{1} C][Abelian C][HasExt.{1} C][Linear K C]{A B Y:C}{n m k:ℕ}(γ:zX A B n)(h:n+m=k):zX B Y m→ₗ[K]zX A Y k:=γ.precompOfLinear K Y h
def c9{C:Type 2}[Category.{1} C][Abelian C][HasExt.{1} C][Linear K C]{A B Y:C}(g:A⟶B):zX B Y 0→ₗ[K]zX A Y 0:=l7 (K:=K) (.mk₀ g) (t8 0)
lemma mm{C:Type 2}[Category.{1} C][Abelian C][HasExt.{1} C][Linear K C](Y:C):(∀{A B:C}(g:A⟶B) (φ:Y⟶Y) (α:zX B Y 0),c9 (K:=
     K) g (α.comp (.mk₀ φ) (t9 0))=(c9 (K:=K) g α).comp (.mk₀ φ) (t9 0))/\
   (∀{A B E:C}(f:A⟶B) (g:B⟶E) (α:zX E Y 0),c9 (K:=K) f (c9 (K:=K) g α)=c9 (K:=K) (f≫g) α)/\
   (∀{A B:C}(p:A⟶B) [Epi p],oM (c9 (K:=K) (Y:=Y) p))/\
   (∀{A B E:C}{f:A⟶B}{g:B⟶E}{w:f≫g=0},
     ShortComplex.ShortExact (.mk f g w)->∀ α,
     c9 (K:=K) (Y:=Y) f α=0↔α∈range (c9 (K:=K) (Y:=Y) g))/\
   (∀{A B E:C}[Projective B]{f:A⟶B}{g:B⟶E}{w:f≫g=0}
     (hS:ShortComplex.ShortExact (.mk f g w)) (m:ℕ),
     oL (l7 (K:=K) (Y:=Y) hS.extClass (rfl:1+m=1+m)))/\
   (∀{A B E:C}{f:A⟶B}{g:B⟶E}{w:f≫g=0}
     (hS:ShortComplex.ShortExact (.mk f g w)) (a:zX A Y 0),
     hS.extClass.comp a (t9 1)=0↔a∈range (c9 (K:=K) (Y:=Y) f)):=
 ⟨λg φ α=>(Ext.comp_assoc (.mk₀ g) α (.mk₀ φ)
    (t8 0) (t9 0) (t8 0)).symm,
  λf g α=>(Ext.comp_assoc (.mk₀ f) (.mk₀ g) α
    (t8 0) (t8 0) (t8 0)).symm.trans
     (z5 (·.comp α (t8 0)) (Ext.mk₀_comp_mk₀ f g)),
  λ{A B} p _=>LinearMap.ker_eq_bot.mp<|(Submodule.eq_bot_iff _).mpr λa h=>by
    rw[<-Ext.homEquiv₀.symm_apply_apply a,<-Ext.mk₀_zero];refine z5 Ext.mk₀<|(cancel_epi p).mp<|Ext.homEquiv₀.symm.injective ?_
    rw[p6];change Ext.mk₀ (p≫Ext.homEquiv₀ a)= .mk₀ 0;rw[<-Ext.mk₀_comp_mk₀]
    exact((z5 (c9 (K:=K) p) (Ext.homEquiv₀.symm_apply_apply a)).trans h).trans (Ext.mk₀_zero _ _).symm,
  λ{A B E f g w} hS α=>⟨Ext.contravariant_sequence_exact₂ hS Y α,by
    rintro⟨β,rfl⟩
    exact((Ext.comp_assoc (.mk₀ f) (.mk₀ g) β
      (t8 0) (t8 0) (t8 0)).symm.trans
       (z5 (·.comp β (t8 0)) ((Ext.mk₀_comp_mk₀ f g).trans
        (w.symm▸Ext.mk₀_zero A E)))).trans (by rw[Ext.zero_comp])⟩,
  λhS m γ=>
    have hz:∀k,k=m+1->∀x:zX _ Y k,x=0:=by rintro _ rfl x;exact Ext.eq_zero_of_projective x
    Ext.contravariant_sequence_exact₃ hS Y γ (hz _ (Nat.add_comm 1 m) _) rfl,
  λ{A B E f _ _} hS a=>⟨Ext.contravariant_sequence_exact₁ hS Y a (t9 1),
    by
       rintro⟨b,rfl⟩
       exact(Ext.comp_assoc hS.extClass (.mk₀ f) b
         (t9 1) (t8 0) (t9 1)).symm.trans
          ((z5 (·.comp b (t9 1)) hS.extClass_comp).trans
           (by rw[Ext.zero_comp]))⟩⟩
lemma iX {R:Type 1}[Ring R][Algebra K R]{A B C D D' M Y:ModuleCat.{1} R} (lm:R->(Y⟶Y)) {g:A⟶B}{δ:D⟶D'}{δ':C⟶D}(n:ℕ) (tA:D →+ (zX A Y 0→ₗ[K]K)) (tAs:∀r y α,tA (r•y) α=tA y (α.comp (.mk₀ (lm r)) (t9 0))) (iA:(zX A Y 0→ₗ[K]K)->D) (hAi:∀ β,tA (iA β)=β) (h1:∀y,δ.hom y=0↔∀ α,tA y (c9 (K:=
  K) g α)=0)
  (U:Submodule K (zX A Y 0))
  (hu:∀r u,u∈U->u.comp (.mk₀ (lm r)) (t9 0)∈U)
  (j:∀ α,c9 (K:=K) g α∈U) (hr:∀y,y∈range δ'.hom↔∀u∈U,tA y u=0)
  (q:U→ₗ[K]zX M Y n) (c:oL q)
  (hqk:∀u,q u=0↔∃ α,c9 (K:=K) g α=u.1)
  (hqp:∀r u,q ⟨u.1.comp (.mk₀ (lm r)) (t9 0),hu r u.1 u.2⟩=(q u).comp (.mk₀ (lm r)) (t9 n)):
  ∃F:ker δ.hom->(zX M Y n→ₗ[K]K),
   (∀a b,F (a+b)=F a+F b)/\
   (∀r y γ,F (r•y) γ=F y (γ.comp (.mk₀ (lm r)) (t9 n)))/\
   oL F/\(∀y,F y=0↔y.1∈range δ'.hom):=by
 let eq:=q.quotKerEquivOfSurjective c
 have hw (y:ker δ.hom) (u) (h:u∈ker q):
   (tA y.1).comp U.subtype u=0:=
  let⟨α,hα⟩:=(hqk u).mp h;(z5 (tA y.1) hα).symm.trans ((h1 y.1).mp y.2 α)
 let F (y:ker δ.hom):=(liftQ _ _ (hw y)).comp eq.symm.toLinearMap
 have hF (y u):F y (q u)=tA y.1 u.1:=
  z5 (liftQ _ _ (hw y)) (eq.symm_apply_apply (Submodule.Quotient.mk u))
 exact⟨F,λa b=>nM λγ=>let⟨u,h⟩:=c γ;h▸(hF (a+b) u).trans
   ((z7 (tA.map_add a.1 b.1) u.1).trans (z6 (· + ·) (hF a u).symm (hF b u).symm)),
  λr y γ=>let⟨u,h⟩:=c γ;h▸(hF (r•y) u).trans ((tAs r y.1 u.1).trans
   ((hF y ⟨_,hu r u.1 u.2⟩).symm.trans (z5 (F y) (hqp r u)))),
  λμ=>by
   obtain⟨β,e⟩:=(μ.comp q).exists_extend
   have he (u):tA (iA β) u.1=μ (q u):=
    (z7 (hAi β) u.1).trans (z7 e u)
   exact⟨⟨iA β,(h1 _).mpr λα=>(he ⟨_,j α⟩).trans (by
    rw[(hqk _).mpr ⟨α,rfl⟩,t5])⟩,
    nM λγ=>let⟨u,h⟩:=c γ;by rw[<-h];exact(hF _ u).trans (he u)⟩,
  λy=>⟨λhy=>(hr y.1).mpr λu m=>
    (hF y ⟨u,m⟩).symm.trans (z7 hy _),
   λhy=>nM λγ=>
    let⟨u,h⟩:=c γ;h▸(hF y u).trans ((hr y.1).mp hy u.1 u.2)⟩⟩
lemma lr {R:Type 1}[Ring R][Algebra K R]{P2 P1 P0 M Y D2 D1 D0:ModuleCat.{1} R}[Projective P0][Projective P1](lm:R->(Y⟶Y)) (d2:P2⟶P1) (d1:P1⟶P0) (ε:P0⟶M) (b0:oM d2.hom) (hx2:oK d2.hom d1.hom) (hx1:oK d1.hom ε.hom) (hε:oL ε.hom) (Q5:D2⟶D1) (Q4:D1⟶D0) {t0:D0 →+ (zX P0 Y 0→ₗ[K]K)}{t1:D1 →+ (zX P1 Y 0→ₗ[K]K)}{k:D2 →+ (zX P2 Y 0→ₗ[K]K)}(h1:∀y,Q4.hom y=0↔∀ α,(t1 y:zX P1 Y 0→ₗ[K]K) (c9 (K:=
  K) d1 α)=0)
  (r1:∀x,x∈range Q4.hom↔∀ α,c9 (K:=K) d1 α=0->(t0 x:_→ₗ[K]K) α=0)
  (h2:∀y,Q5.hom y=0↔∀ α,(k y:zX P2 Y 0→ₗ[K]K) (c9 (K:=K) d2 α)=0)
  (r2:∀x,x∈range Q5.hom↔∀ α,c9 (K:=K) d2 α=0->t1 x α=0)
  (b1:oM k)
  (s0:∀r y α,t0 (r•y) α=t0 y (α.comp (.mk₀ (lm r)) (t9 0)))
  (s₁:∀r y α,t1 (r•y) α=t1 y (α.comp (.mk₀ (lm r)) (t9 0)))
  (s2:∀r y α,k (r•y) α=k y (α.comp (.mk₀ (lm r)) (t9 0)))
  (i0:_->D0) (hi0:∀ β,t0 (i0 β)=β)
  (i1:_->D1) (aM:∀ β,t1 (i1 β)=β)
  (i2:_->D2) (aL:∀ β,k (i2 β)=β):
  (∃F0:D0->(zX M Y 0→ₗ[K]K),(∀a b,F0 (a+b)=F0 a+F0 b)/\
    (∀r y γ,F0 (r•y) γ=F0 y (γ.comp (.mk₀ (lm r)) (t9 0)))/\
    oL F0/\∀x,F0 x=0↔x∈range Q4.hom)/\
  (∃F1:ker Q4.hom->(zX M Y 1→ₗ[K]K),
    (∀a b,F1 (a+b)=F1 a+F1 b)/\
    (∀r y γ,F1 (r•y) γ=F1 y (γ.comp (.mk₀ (lm r)) (t9 1)))/\
    oL F1/\∀y,F1 y=0↔y.1∈range Q5.hom)/\
  (∃F2:ker Q5.hom->(zX M Y 2→ₗ[K]K),
    (∀a b,F2 (a+b)=F2 a+F2 b)/\
    (∀r y γ,F2 (r•y) γ=F2 y (γ.comp (.mk₀ (lm r)) (t9 2)))/\
    oN F2):=by
 obtain⟨a0,hpc,j,pker,bsur,bker⟩:=mm (K:=K) Y
 have hpo {A B:ModuleCat.{1} R} (g:A⟶B) (r:R):=a0 g (lm r)
 have pinj {A B:ModuleCat.{1} R}{p:A⟶B} (hp:oL p.hom):
    oM (c9 (K:=K) (Y:=Y) p):=
  have:=(ModuleCat.epi_iff_surjective p).mpr hp;j p
 let ι:ModuleCat.of R (ker ε.hom)⟶P0:=ModuleCat.ofHom (ker ε.hom).subtype
 let π:P1⟶ModuleCat.of R (ker ε.hom):=
  ModuleCat.ofHom (d1.hom.codRestrict _ hx1.apply_apply_eq_zero)
 have hπs:oL π.hom:=λz=>let⟨x,hx⟩:=(hx1 z.1).mp z.2;⟨x,oq hx⟩
 have c:=cM ι ε (ok<|nM Subtype.prop)
  Subtype.val_injective (λx=>⟨λh=>⟨⟨x,h⟩,rfl⟩,by rintro⟨y,rfl⟩;exact y.2⟩) hε
 have hS1:=cM d2 π (ok<|nM λx=>
  oq (hx2.apply_apply_eq_zero x)) b0
  (λx=>⟨λh=>(hx2 x).mp (z5 Subtype.val h),
    by rintro⟨y,rfl⟩;exact oq (hx2.apply_apply_eq_zero y)⟩) hπs
 have hkr (α):c9 (K:=K) (Y:=Y) d1 α=0↔α∈range (c9 (K:=K) ε):=
  ⟨λh=>(pker c α).mp (pinj hπs ((hpc π ι α).trans (h.trans (t5 _).symm))),
   λh=>(hpc π ι α).symm.trans (by rw[(pker c α).mpr h,t5])⟩
 let eε:=LinearEquiv.ofInjective (c9 (K:=K) (Y:=Y) ε) (pinj hε)
 have hU:range (c9 (K:=K) (Y:=Y) π)=ker (c9 (K:=K) d2):=
  SetLike.ext λα=>(pker hS1 α).symm
 let eπ:=(LinearEquiv.ofInjective (c9 (K:=K) (Y:=Y) π) (pinj hπs)).trans
  (LinearEquiv.ofEq _ _ hU)
 have a3 (r:R) (u) (m:u∈ker (c9 (K:=K) (Y:=Y) d2)):
    u.comp (.mk₀ (lm r)) (t9 0)∈ker (c9 (K:=K) (Y:=Y) d2):=
  (hpo d2 r u).trans ((z5 (·.comp (.mk₀ (lm r)) (t9 0)) m).trans
    (by rw[Ext.zero_comp]))
 let q0:=l7 (K:=K) (Y:=Y) c.extClass (rfl:1+0=1)
 let q1:=l7 (K:=K) (Y:=Y) c.extClass (rfl:1+1=2)
 obtain⟨F2,a₂,s2,W8,k2⟩:=iX lm (g:=d2) (δ:=Q5) (δ':=(0:D2⟶D2)) 2
  k s2 i2 aL h2 ⊤ (λ_ _ _=>trivial) (λ_=>trivial)
  (λy=>⟨by
    rintro⟨_,rfl⟩ _ _;simp,
    λh=>⟨0,(t5 _).trans<|b1<|(t5 _).trans (nM λα=>h α trivial).symm⟩⟩)
  ((q1.comp (l7 (K:=K) (Y:=Y) hS1.extClass (rfl:1+0=1))).comp Submodule.topEquiv.toLinearMap)
  (((bsur c 1).comp (bsur hS1 0)).comp Submodule.topEquiv.surjective)
  (λu=>⟨λh=>(bker hS1 u.1).mp<|by
     obtain⟨w,hw⟩:=Ext.contravariant_sequence_exact₁ c Y _ (rfl:1+1=2) h
     rwa [Ext.eq_zero_of_projective w,Ext.comp_zero,eq_comm] at hw,
    λh=>(z5 q1 ((bker hS1 u.1).mpr h)).trans (t5 _)⟩)
  (λr u=>(z5 q1 (Ext.comp_assoc hS1.extClass u.1 (.mk₀ (lm r))
    (t9 1) (t9 0) (t9 1)).symm).trans
     (Ext.comp_assoc c.extClass (hS1.extClass.comp u.1 (t9 1)) (.mk₀ (lm r)) (rfl:1+1=2) (t9 1) (t9 2)).symm)
 exact⟨⟨λy=>((t0 y).comp (range (c9 (K:=K) ε)).subtype).comp eε.toLinearMap,
    λa b=>nM λγ=>z7 (t0.map_add a b) _,
    λr y γ=>(s0 r y _).trans (z5 (t0 y) (hpo ε r γ).symm),
    λμ=>let⟨β,ad⟩:=(μ.comp eε.symm.toLinearMap).exists_extend
     ⟨i0 β,nM λγ=>(z7 (hi0 β) _).trans ((z7 ad (eε γ)).trans (z5 μ (eε.symm_apply_apply γ)))⟩,
    λx=>⟨λh=>(r1 x).mpr λα hα=>let⟨γ,e⟩:=(hkr α).mp hα
       e▸z7 h γ,
     λh=>nM λγ=>(r1 x).mp h _ ((hkr _).mpr ⟨γ,rfl⟩)⟩⟩,
  iX lm (g:=d1) (δ:=Q4) (δ':=Q5) 1 t1 s₁ i1 aM h1 _ a3
    (λα=>hU▸⟨c9 (K:=K) ι α,hpc π ι α⟩) r2 (q0.comp eπ.symm.toLinearMap)
    ((bsur c 0).comp eπ.symm.surjective)
    (λu=>(bker c _).trans
     ⟨λ⟨α,h⟩=>⟨α,(hpc π ι α).symm.trans ((z5 (λz=>(eπ z).1) h).trans
        (z5 Subtype.val (eπ.apply_symm_apply u)))⟩,
      λ⟨α,h⟩=>⟨α,eπ.injective<|oq<|(hpc π ι α).trans (h.trans (z5 Subtype.val (eπ.apply_symm_apply u)).symm)⟩⟩)
    (λr u=>by
     obtain⟨z,rfl⟩:=eπ.surjective u
     let w:ker (c9 (K:=K) (Y:=Y) d2):=⟨_,a3 r (eπ z).1 (eπ z).2⟩
     have he:eπ.symm w=z.comp (.mk₀ (lm r)) (t9 0):=eπ.injective<|oq<|
       (z5 Subtype.val (eπ.apply_symm_apply w)).trans (hpo π r z).symm
     exact(z5 q0 he).trans ((Ext.comp_assoc c.extClass z (.mk₀ (lm r))
       (t9 1) (t9 0) (t9 1)).symm.trans
        (z5 (λt=>(q0 t).comp (.mk₀ (lm r)) (t9 1)) (eπ.symm_apply_apply z).symm))),
  ⟨F2,a₂,s2,
    λa b h=>oq<|nJ<|by
     obtain⟨_,e⟩:=(k2 (a-b)).mp<|add_right_cancel (b:=F2 b)<|(a₂ (a-b) b).symm.trans ((z5 F2 (ox a b)).trans (h.trans (t8 _).symm))
     exact e.symm,W8⟩⟩
lemma iZ{V:Type}[zI V][zE V][Quiver.{1} V]{P2 P1 P0 M D2 D1 D0:ModuleCat.{1} (w3 K V)ᵐᵒᵖ}[Projective P0][Projective P1](d2:P2⟶P1)(d1:P1⟶P0)(ε:P0⟶M)(k:oM d2.hom)(j:oK d2.hom d1.hom)(hx1:oK d1.hom ε.hom)(hε:oL ε.hom)(Q5:D2⟶D1)(Q4:D1⟶D0)(e0:D0≅oS K V P0 0)(e1:D1≅oS K V P1 0)(e2:D2≅oS K V P2 0)(a3:∀y (φ:P0⟶oQ K V),(e0.hom.hom (Q4.hom y)).func (.mk₀ φ)=(e1.hom.hom y).func (.mk₀ (d1≫φ)))(w:∀z (φ:P1⟶oQ K V),(e1.hom.hom (Q5.hom z)).func (.mk₀ φ)=(e2.hom.hom z).func (.mk₀ (d2≫φ))):(∃f0:D0⟶oS K V M 0,oL f0.hom/\ ker f0.hom=range Q4.hom)/\ (∃f1:ModuleCat.of _ (ker Q4.hom)⟶oS K V M 1,oL f1.hom/\ ∀y:ker Q4.hom,f1.hom y=0↔y.1∈range Q5.hom)/\ (∃_:ModuleCat.of _ (ker Q5.hom)≅oS K V M 2,True):=by
 let tf {A D} (e:D≅oS K V A 0):
    D →+ (zX A (oQ K V) 0→ₗ[K]K):=
  mk' (λy=>(e.hom.hom y).1) λa b=>by rw[s5];rfl
 have tfi {A D} (e:D≅oS K V A 0):oM (tf e):=λ_ _ h=>
  (ConcreteCategory.bijective_of_isIso e.hom).1 (z5 pe h)
 have tfs {A D} (e:D≅oS K V A 0) (r:(w3 K V)ᵐᵒᵖ) (y) (α):
    tf e (r•y) α=tf e y (α.comp (.mk₀ (envLeftMulEnd K V r.unop)) (t9 0)):=
  z7 (z5 ExtDualSpace.func (s7 e.hom.hom r y)) α
 have tfr {A D} (e:D≅oS K V A 0) (β):tf e (e.inv.hom ⟨β⟩)=β:=
  z5 ExtDualSpace.func (ns e.inv_hom_id (⟨β⟩:oS K V _ 0))
 have adj {A B D D':ModuleCat.{1} (w3 K V)ᵐᵒᵖ}{g:A⟶B}{δ:D⟶D'} (eA:D≅oS K V A 0)
    (eB:D'≅oS K V B 0) (hc:∀y (φ:B⟶oQ K V),tf eB (δ.hom y) (.mk₀ φ)=tf eA y (.mk₀ (g≫φ))):
    (∀y,δ.hom y=0↔∀ α,tf eA y (c9 (K:=K) g α)=0)/\
    (∀x,x∈range δ.hom↔∀ α,c9 (K:=K) g α=0->tf eB x α=0):=by
  have h1 (y α):tf eB (δ.hom y) α=tf eA y (c9 (K:=K) g α):=by
    rw[<-Ext.homEquiv₀.symm_apply_apply α]
    exact(hc y _).trans (z5 (tf eA y) (Ext.mk₀_comp_mk₀ g _)).symm
  refine⟨λy=>⟨λh α=>by
    rw[<-h1,h,t5];rfl,
     λh=>tfi eB ((nM λα=>(h1 y α).trans (h α)).trans (t5 _).symm)⟩,
    λx=>⟨by rintro⟨y,rfl⟩ α hα;rw[h1,hα,t5],λhx=>?_⟩⟩
  obtain⟨β,c⟩:=dual_factor_of_ker (c9 (K:=K) g) (tf eB x) hx
  exact⟨eA.inv.hom ⟨β⟩,tfi eB<|nM λα=>(h1 _ α).trans ((z7 (tfr eA β) _).trans (z7 c α))⟩
 obtain⟨h1,r1⟩:=adj e1 e0 a3;obtain⟨h2,r2⟩:=adj e2 e1 w
 obtain⟨⟨F0,a0,s0,W5,k0⟩,⟨F1,a₁,s₁,W7,k1⟩,⟨F2,a₂,s2,b2⟩⟩:=
  lr (λr=>envLeftMulEnd K V r.unop) d2 d1 ε k j hx1 hε Q5 Q4
    h1 r1 h2 r2 (tfi e2) (tfs e0) (tfs e1) (tfs e2)
    (e0.inv.hom ⟨·⟩) (tfr e0) (e1.inv.hom ⟨·⟩) (tfr e1) (e2.inv.hom ⟨·⟩) (tfr e2)
 let mkH {N:ModuleCat.{1} (w3 K V)ᵐᵒᵖ}{i:ℕ} (F:N->(zX M (oQ K V) i→ₗ[K]K))
    (ha:∀a b,F (a+b)=F a+F b)
    (hs:∀(r:(w3 K V)ᵐᵒᵖ) y γ,F (r•y) γ=F y (γ.comp (.mk₀ (envLeftMulEnd K V r.unop)) (t9 i))):
    N⟶oS K V M i:=
  ModuleCat.ofHom ⟨⟨(⟨F ·⟩),λa b=>z5 pe (ha a b)⟩,λr y=>z5 pe (nM (hs r y))⟩
 have:=(ConcreteCategory.isIso_iff_bijective (mkH (N:= .of _ (ker Q5.hom)) F2 a₂ s2)).mpr
  ⟨λ_ _ h=>b2.1 (z5 ExtDualSpace.func h),
   λμ=>let⟨y,h⟩:=b2.2 μ.1;⟨y,z5 pe h⟩⟩
 exact⟨⟨mkH F0 a0 s0,λμ=>let⟨y,h⟩:=W5 μ.1;⟨y,z5 pe h⟩,
    SetLike.ext λx=>⟨λh=>(k0 x).mp (z5 ExtDualSpace.func h),λh=>z5 pe ((k0 x).mpr h)⟩⟩,
  ⟨mkH (N:= .of _ (ker Q4.hom)) F1 a₁ s₁,λμ=>let⟨y,h⟩:=W7 μ.1;⟨y,z5 pe h⟩,
    λy=>⟨λh=>(k1 y).mp (z5 ExtDualSpace.func h),λh=>z5 pe ((k1 y).mpr h)⟩⟩,
  ⟨asIso (mkH (N:= .of _ (ker Q5.hom)) F2 a₂ s2),trivial⟩⟩
end
section
variable {K V:Type}[Field K][Quiver.{1} V]
lemma PathAlgebra.ext_coeff{a b:pf K V}(h:a.coeff=b.coeff):a=b:=by cases a;cases b;exact z5 PathAlgebra.mk h
lemma dJ[zE V](p q:pg V):pathMulBilin K V (single p 1) (single q 1)=pathBasisMul K V p q:=
 (z7 ((Finsupp.linearCombination_single (R:=K) (1:K) p).trans
  (one_smul K _)) _).trans ((Finsupp.linearCombination_single (R:=K) (1:K) q).trans
   (one_smul K _))
lemma j7{E:Type 1}[y0 E][t4 K E](B:(pg V →₀ K)→ₗ[K](pg V →₀ K)→ₗ[K]E)(h:∀p q,B (single p 1) (single q 1)=0)(x y):B x y=0:=z7 (z7 (Finsupp.lhom_ext' λp=>LinearMap.ext_ring (Finsupp.lhom_ext' λq=>LinearMap.ext_ring (h p q)):B=0) x) y
def cT{u v:V}(p:zR u v):pf K V:=⟨single ⟨u,v,p⟩ 1⟩
lemma eR[zI V][zE V]{W7 c W8 e:V}(p:zR W7 c)(q:zR W8 e):cT (K:=
  K) p*cT q=if h:c=W8 then cT (p.comp (h▸q)) else 0:=
 PathAlgebra.ext_coeff<|(dJ ⟨W7,c,p⟩ ⟨W8,e,q⟩).trans<|by
  by_cases h:c=W8
  · subst h;simp only[pathBasisMul,pathCompEq,s8 rfl];rfl
  · simp only[pathBasisMul,s9 h];rfl
lemma e7[zI V][zE V][zB V](a:pf K V):a=∑q:pg V,a.coeff q•cT q.2.2:=
 PathAlgebra.ext_coeff<|Finsupp.ext λr=>by
  classical
  have hs:(∑q:pg V,a.coeff q•cT (K:=K) q.2.2).coeff r=
    ∑q:pg V,a.coeff q *(single (⟨q.1,q.2.1,q.2.2⟩:pg V) (1:K)) r:=
   s6 (mk' (λx:pf K V=>x.coeff r) λ_ _=>rfl) _ _
  rw[hs,r8 r (λq _ h=>by simp[Finsupp.single_eq_of_ne h.symm])
   (λh=>absurd (mem_univ r) h),Finsupp.single_eq_same,mul_one]
lemma nc{a b a' b':V}{p:zR a b}{p':zR a' b'}(h:(⟨a,b,p⟩:pg V)=⟨a',b',p'⟩):a=a':=
 by cases h;rfl
lemma nb{a b a' b':V}{p:zR a b}{p':zR a' b'}(h:(⟨a,b,p⟩:pg V)=⟨a',b',p'⟩):b=b':=
 by cases h;rfl
lemma nr{a b:V}{p p':zR a b}(h:(⟨a,b,p⟩:pg V)=⟨a,b,p'⟩):p=p':=
 by cases h;rfl
lemma qpath_eq_iff{u v:V}{p q:zR u v}:(⟨u,v,p⟩:pg V)=⟨u,v,q⟩↔p=q:=⟨nr,λh=>h▸rfl⟩
end
structure QB (K V:Type) [Field K][Quiver.{1} V]:Type 2 where
 S:V->V->Type 1
 A:∀u v,y0 (S u v)
 M:∀u v,@Module K (S u v) _ (A u v).toAddCommMonoid
 L:∀{W7 W8:V},(W7⟶W8)->∀v:V,
  @LinearMap K K _ _ (RingHom.id K) (S W8 v) (S W7 v)
   (A W8 v).toAddCommMonoid (A W7 v).toAddCommMonoid (M W8 v) (M W7 v)
 R:∀{v1 v2:V},(v1⟶v2)->∀u:V,
  @LinearMap K K _ _ (RingHom.id K) (S u v1) (S u v2)
   (A u v1).toAddCommMonoid (A u v2).toAddCommMonoid (M u v1) (M u v2)
 C:∀{W7 W8 v1 v2:V}(e1:W7⟶W8) (e2:v1⟶v2) (x:S W8 v1),
  L e1 v2 (R e2 W8 x)=R e2 W7 (L e1 v1 x)
abbrev w6:=dynkinCoxeterNumber
namespace QB
section
variable {K V:Type}[Field K][Quiver.{1} V]
instance instAddSpace (X:QB K V)(u v:V):y0 (X.S u v):=X.A u v
instance instModSpace (X:QB K V)(u v:V):t4 K (X.S u v):=X.M u v
structure Hom (X Y:QB K V):Type 1 where
 p:∀u v:V,X.S u v→ₗ[K]Y.S u v
 J:∀{W7 W8:V}(e:W7⟶W8) (v:V) (x:X.S W8 v),
  p W7 v (X.L e v x)=Y.L e v (p W8 v x)
 G:∀{v1 v2:V}(e:v1⟶v2) (u:V) (x:X.S u v1),
  p u v2 (X.R e u x)=Y.R e u (p u v1 x)
lemma Hom.ext{X Y:QB K V}{f g:Hom X Y}(h:∀u v x,f.p u v x=g.p u v x):f=g:=by
 cases f;cases g;simp only[Hom.mk.injEq]
 exact z2 λu v=>nM (h u v)
def Hom.id(X:QB K V):Hom X X:=⟨λ_ _=> .id,λ_ _ _=>rfl,λ_ _ _=>rfl⟩
def Hom.comp{X Y Z:QB K V}(g:Hom Y Z)(f:Hom X Y):Hom X Z:=
 ⟨λu v=>(g.p u v).comp (f.p u v),
  λe v x=>(z5 _ (f.J e v x)).trans (g.J e v _),
  λe u x=>(z5 _ (f.G e u x)).trans (g.G e u _)⟩
def Hom.zero(X Y:QB K V):Hom X Y:=⟨λ_ _=>0,λ_ _ _=>(t5 _).symm,λ_ _ _=>(t5 _).symm⟩
def Hom.add{X Y:QB K V}(f g:Hom X Y):Hom X Y:=
 ⟨λu v=>f.p u v+g.p u v,
  λe v x=>by simp only[LinearMap.add_apply,f.J,g.J,s5],
  λe u x=>by simp only[LinearMap.add_apply,f.G,g.G,s5]⟩
def Hom.neg{X Y:QB K V}(f:Hom X Y):Hom X Y:=
 ⟨λu v=>-f.p u v,
  λe v x=>by simp only[LinearMap.neg_apply,f.J,r3],
  λe u x=>by simp only[LinearMap.neg_apply,f.G,r3]⟩
structure d0 (X Y:QB K V):Type 1 where
 hom:Hom X Y
 inv:Hom Y X
 left_inv:∀u v x,inv.p u v (hom.p u v x)=x
 right_inv:∀u v y,hom.p u v (inv.p u v y)=y
def l(X:QB K V):∀{W7 W8:V},zR W7 W8->∀v:V,X.S W8 v→ₗ[K]X.S W7 v
 | _,_,.nil,_=> .id
 | _,_,.cons p e,v=>(l X p v).comp (X.L e v)
def rP(X:QB K V):∀{v1 v2:V},zR v1 v2->∀u:V,X.S u v1→ₗ[K]X.S u v2
 | _,_,.nil,_=> .id
 | _,_,.cons q e,u=>(X.R e u).comp (rP X q u)
lemma lactPath_comp(X:QB K V){a b c:V}(p:zR a b)(q:zR b c)(v:V)(x:X.S c v):X.l (p.comp q) v x=X.l p v (X.l q v x):=by
 induction q with
 | nil=>simp[l]
 | cons _ e ih=>
  simp only[Path.comp_cons,l,x9];exact ih _
lemma ractPath_comp(X:QB K V){a b c:V}(p:zR a b)(q:zR b c)(u:V)(x:X.S u a):X.rP (p.comp q) u x=X.rP q u (X.rP p u x):=by
 induction q with
 | nil=>simp[rP]
 | cons _ e ih=>
  simp only[Path.comp_cons,rP,x9];exact z5 _ ih
lemma lactPath_ractPath(X:QB K V){a b c d:V}(p:zR a b)(q:zR c d)(x:X.S b c):X.l p d (X.rP q b x)=X.rP q a (X.l p c x):=by
 induction p with
 | nil=>simp[l]
 | cons p e ih=>
  simp only[l,x9];refine(z5 _ ?_).trans (ih _)
  clear p ih;induction q with
  | nil=>simp[rP]
  | cons q f hq=>simp only[rP,x9];rw[X.C,hq]
lemma Hom.P{X Y:QB K V}(f:Hom X Y){a b:V}(p:zR a b)(v:V)(x:X.S b v):f.p a v (X.l p v x)=Y.l p v (f.p b v x):=by
 induction p with
 | nil=>simp[l]
 | cons p e ih=>simp only[l,x9];rw[ih,f.J]
lemma Hom.Q{X Y:QB K V}(f:Hom X Y){a b:V}(p:zR a b)(u:V)(x:X.S u a):f.p u b (X.rP p u x)=Y.rP p u (f.p u a x):=by
 induction p with
 | nil=>simp[rP]
 | cons p e ih=>simp only[rP,x9];rw[f.G,ih]
structure a8 (X:QB K V):Type 1 where
 val:∀u v:V,X.S u v
instance instAddCommGroupCarrier (X:QB K V):
  y0 (a8 X):=
 let _:Zero (a8 X):=⟨⟨0⟩⟩
 let _:Add (a8 X):=⟨λa b=>⟨a.1+b.1⟩⟩
 let _:Neg (a8 X):=⟨λa=>⟨-a.1⟩⟩
 let _:Sub (a8 X):=⟨λa b=>⟨a.1-b.1⟩⟩
 let _:SMul ℕ (a8 X):=⟨λn a=>⟨n•a.1⟩⟩
 let _:SMul ℤ (a8 X):=⟨λz a=>⟨z•a.1⟩⟩
 Function.Injective.addCommGroup a8.val
  (λ(⟨_⟩:a8 X) ⟨_⟩=>z5 a8.mk)
  rfl (λ_ _=>rfl) (λ_=>rfl) (λ_ _=>rfl) (λ_ _=>rfl) (λ_ _=>rfl)
instance instModuleCarrier (X:QB K V):t4 K (a8 X):=
 let _:SMul K (a8 X):=⟨λc a=>⟨c•a.1⟩⟩
 Function.Injective.module K (mk' a8.val λ_ _=>rfl) (λ(⟨_⟩:a8 X) ⟨_⟩=>z5 a8.mk) λ_ _=>rfl
def jS (X:QB K V) [zE V] (q:pg V):
  Module.End K (a8 X):=
 let f (x:a8 X):a8 X:=
  ⟨λu v=>if h:q.1=u then h▸X.l q.2.2 v (x.val q.2.1 v) else 0⟩
 ⟨⟨f,λx y=>z5 a8.mk<|z2 λu v=>by
   change (f (x+y)).val u v=(f x).val u v+(f y).val u v;dsimp only[f]
   split_ifs with h
   · subst h;exact s5 (X.l q.2.2 v) (x.val q.2.1 v) (y.val q.2.1 v)
   · exact(t9 0).symm⟩,
  λc x=>z5 a8.mk<|z2 λu v=>by
   change (f (c•x)).val u v=c•(f x).val u v;dsimp only[f];split_ifs with h
   · subst h;exact s7 (X.l q.2.2 v) c (x.val q.2.1 v)
   · exact(smul_zero c).symm⟩
def jM (X:QB K V) [zE V] (q:pg V):
  Module.End K (a8 X):=
 let f (x:a8 X):a8 X:=
  ⟨λu v=>if h:q.2.1=v then h▸X.rP q.2.2 u (x.val u q.1) else 0⟩
 ⟨⟨f,λx y=>z5 a8.mk<|z2 λu v=>by
   change (f (x+y)).val u v=(f x).val u v+(f y).val u v;dsimp only[f]
   split_ifs with h
   · subst h;exact s5 (X.rP q.2.2 u) (x.val u q.1) (y.val u q.1)
   · exact(t9 0).symm⟩,
  λc x=>z5 a8.mk<|z2 λu v=>by
   change (f (c•x)).val u v=c•(f x).val u v;dsimp only[f];split_ifs with h
   · subst h;exact s7 (X.rP q.2.2 u) c (x.val u q.1)
   · exact(smul_zero c).symm⟩
def cZ (X:QB K V) [zI V][zE V]:
  w3 K V→ₐ[K] (Module.End K (a8 X))ᵐᵒᵖ:=
 let E:=Module.End K (a8 X)
 let lM:=Finsupp.linearCombination K (jS X);let rM:=Finsupp.linearCombination K (jM X)
 let f1 (f:pg V->E) q:Finsupp.linearCombination K f (.single q 1)=f q:=
  (Finsupp.linearCombination_single (R:=K) (1:K) q).trans (one_smul K _)
 let mk1 (M:(pg V →₀ K)→ₗ[K]E)
   (h:∀u v (x:a8 X),(∑w:V,(M (.single ⟨w,w,.nil⟩ 1) x).val u v)=x.val u v):
   op (M (1:pf K V).coeff)=1:=
  z5 (@op E)<|nM λx=>z5 a8.mk<|z1 λu=>
   z1 λv=>by change (M (∑w:V,single ⟨w,w,.nil⟩ 1) x).val u v=x.val u v;rw[s6];exact(s6 (mk' (λk:E=>(k x).val u v) λ_ _=>rfl) _ _).trans (h u v x)
 Algebra.TensorProduct.lift
  (AlgHom.ofLinearMap ⟨⟨λa=> .op (lM a.unop.coeff),
    λ_ _=>z5 (@op E) (s5 lM _ _)⟩,
    λ_ _=>z5 (@op E) (s7 lM _ _)⟩
   (mk1 lM λu v x=>(aE u _ λw h=>by
     dsimp only[lM];rw[f1];exact dif_neg h).trans
    (by dsimp only[lM];rw[f1];change (if h:u=u then _ else 0)=_;rw[dif_pos rfl];unfold l;rfl))
   λa b=>z5 (@op E)<|eq_of_sub_eq_zero<|j7
    ((pathMulBilin K V).compr₂ lM-(LinearMap.mul K E).compl₁₂ lM lM)
    (λ⟨s₁,t1,p⟩ ⟨s2,t2,q⟩=>nK<|by
     change lM (pathMulBilin K V _ _)=lM _*lM _
     rw[dJ,f1,f1];dsimp only[pathBasisMul,pathCompEq]
     ext x:1;refine z5 a8.mk (z2 λu v=>?_)
     by_cases h:t1=s2 <;> [subst h;simp only[s9 h,t5]]
     · rw[s8 rfl,f1];by_cases hu:s₁=u <;> [subst hu;simp[jS,hu]];simp[jS,X.lactPath_comp]
     · exact if hu:s₁=u then by subst hu;simp[jS,Ne.symm h];rfl else by dsimp[jS];rw[dif_neg hu];rfl)
    b.unop.coeff a.unop.coeff)
  (AlgHom.ofLinearMap ⟨⟨λa=> .op (rM a.coeff),
    λ_ _=>z5 (@op E) (s5 rM _ _)⟩,
    λ_ _=>z5 (@op E) (s7 rM _ _)⟩
   (mk1 rM λu v x=>(aE v _ λw h=>by
     dsimp only[rM];rw[f1];exact dif_neg h).trans
    (by dsimp only[rM];rw[f1];change (if h:v=v then _ else 0)=_;rw[dif_pos rfl];unfold rP;rfl))
   λa b=>z5 (@op E)<|eq_of_sub_eq_zero<|j7
    ((pathMulBilin K V).compr₂ rM-((LinearMap.mul K E).compl₁₂ rM rM).flip)
    (λ⟨s₁,t1,p⟩ ⟨s2,t2,q⟩=>nK<|by
     change rM (pathMulBilin K V _ _)=rM _*rM _
     rw[dJ,f1,f1];dsimp only[pathBasisMul,pathCompEq]
     ext x:1;refine z5 a8.mk (z2 λu v=>?_)
     by_cases h:t1=s2 <;> [subst h;simp only[s9 h,t5]]
     ·
      rw[s8 rfl,f1];by_cases hv:t2=v <;> [subst hv;simp[jM,hv]]
      simp[jM,X.ractPath_comp]
     ·
      by_cases hv:t2=v;· subst hv;simp[jM,h];rfl
      · dsimp[jM];rw[dif_neg hv];rfl) a.coeff b.coeff)
  λa b=>Commute.op<|(eq_of_sub_eq_zero<|j7
   (((LinearMap.mul K E).compl₁₂ rM lM).flip-(LinearMap.mul K E).compl₁₂ lM rM)
   (λ⟨s₁,t1,p⟩ ⟨s2,t2,q⟩=>nK<|by
    change rM _*lM _=lM _*rM _;rw[f1,f1];ext x:1
    refine z5 a8.mk (z2 λu v=>?_)
    change (jM X _ (jS X _ x)).val u v=(jS X _ (jM X _ x)).val u v
    dsimp only[jS,jM,LinearMap.coe_mk,AddHom.coe_mk]
    by_cases hu:s₁=u <;> by_cases hv:t2=v
    · subst hu hv;simp only[↓reduceDIte];exact(X.lactPath_ractPath p q _).symm
    · subst hu;simp only[↓reduceDIte,s9 hv,t5]
    · subst hv;simp only[↓reduceDIte,s9 hu,t5]
    · simp only[s9 hu,s9 hv]) a.unop.coeff b.coeff).symm
instance instModEnvCarrier (X:QB K V) [zI V][zE V]:
  t4 (w3 K V)ᵐᵒᵖ (a8 X) where
 smul r x:=(cZ X r.unop).unop x
 one_smul x:=z7 (z5 unop (cZ X).map_one) x
 mul_smul a b x:=z7 (z5 unop
  ((cZ X).map_mul b.unop a.unop)) x
 smul_zero r:=t5 (cZ X r.unop).unop
 smul_add r x y:=s5 (cZ X r.unop).unop x y
 add_smul a b x:=z7 (z5 unop
  ((cZ X).map_add a.unop b.unop)) x
 zero_smul x:=z7 (z5 unop (cZ X).map_zero) x
def toMod(X:QB K V)[zI V][zE V]:ModuleCat.{1} (w3 K V)ᵐᵒᵖ:=ModuleCat.of (w3 K V)ᵐᵒᵖ (a8 X)
def bh[zI V][zE V]{a b c d:V}(p:zR a b)(q:zR c d):w3 K V:=op (cT (K:=K) p)⊗ₜ[K]cT (K:=K) q
lemma bZ(X:QB K V)[zI V][zE V](c:K)(x:a8 X):op (algebraMap K (w3 K V) c)•x=c•x:=by change (cZ X (algebraMap K _ c)).unop x=c•x;rw[AlgHom.commutes];rfl
lemma dP{X:QB K V}[zI V][zE V](c:K)(z:w3 K V)(m:a8 X):op (c•z)•m=c•(op z•m):=z7 (z5 unop (s7 (cZ X) c z)) m
lemma fk (X:QB K V) [zI V][zE V]{a b c d:V}
  (p:zR a b) (q:zR c d) (m:a8 X) (u v:V):
  (op (bh (K:=K) p q)•m).val u v=
   if h:a=u/\d=v then h.1▸h.2▸X.l p d (X.rP q b (m.val b c)) else 0:=by
 have hl:(Finsupp.linearCombination K (jS X) (single ⟨a,b,p⟩ 1):
   Module.End K (a8 X))=jS X ⟨a,b,p⟩:=
  (Finsupp.linearCombination_single (R:=K) (1:K) _).trans (one_smul K _)
 have hr:(Finsupp.linearCombination K (jM X) (single ⟨c,d,q⟩ 1):
   Module.End K (a8 X))=jM X ⟨c,d,q⟩:=
  (Finsupp.linearCombination_single (R:=K) (1:K) _).trans (one_smul K _)
 have he:(cZ X (bh p q)).unop=(jM X ⟨c,d,q⟩).comp (jS X ⟨a,b,p⟩):=
  z6 LinearMap.comp hr hl
 change ((cZ X (bh p q)).unop m).val u v=_;rw[he]
 change (jM X ⟨c,d,q⟩ (jS X ⟨a,b,p⟩ m)).val u v=_
 dsimp only[jS,jM,LinearMap.coe_mk,AddHom.coe_mk]
 by_cases h1:a=u
 ·
  subst h1;by_cases h2:d=v
  ·
   subst h2;rw[s8 rfl,s8 rfl,s8 ⟨rfl,rfl⟩]
   exact(X.lactPath_ractPath p q _).symm
  · simp only[h2,and_false,↓reduceDIte]
 ·
  by_cases h2:d=v
  · subst h2;simp only[h1,false_and,↓reduceDIte,t5]
  · simp only[h1,h2,false_and,↓reduceDIte]
lemma gg [zI V][zE V]{E F:Type 1}
  [y0 E][t4 K E][t4 (w3 K V)ᵐᵒᵖ E]
  [y0 F][t4 K F][t4 (w3 K V)ᵐᵒᵖ F]
  (hE:∀(c:K)(z:w3 K V) (x:E),op (c•z)•x=c•(op z•x))
  (hF:∀(c:K)(z:w3 K V) (y:F),op (c•z)•y=c•(op z•y)) (φ:E→ₗ[K]F)
  (hb:∀{a b c d:V}(p:zR a b) (q:zR c d) x,φ (op (bh (K:=K) p q)•x)=op (bh (K:=K) p q)•φ x)
  (r:(w3 K V)ᵐᵒᵖ) (x:E):φ (r•x)=r•φ x:=by
 let P (z:w3 K V):=φ (op z•x)=op z•φ x
 have k:P 0:=(z5 φ (zero_smul (w3 K V)ᵐᵒᵖ x)).trans (φ.map_zero.trans (zero_smul (w3 K V)ᵐᵒᵖ (φ x)).symm)
 have w:∀{u v},P u->P v->P (u+v):=λhu hv=>by simp only[P,MulOpposite.op_add,add_smul,s5,hu,hv]
 have ps:∀q c,(⟨single q c⟩:pf K V)=c•cT q.2.2:=λ_ _=>
  PathAlgebra.ext_coeff (by change single _ _=_•single _ 1;simp)
 have iL:∀b ca,P (.op ⟨ca⟩ ⊗ₜ b):=λb ca=>Finsupp.induction_linear ca
  (by have:(⟨0⟩:pf K V)=0:=rfl;dsimp[P];rw[this,MulOpposite.op_zero,TensorProduct.zero_tmul];exact k)
  (λu v h1 h2=>by
   have:(⟨u+v⟩:pf K V)=⟨u⟩+⟨v⟩:=rfl
   change P (.op ⟨u+v⟩ ⊗ₜ b);rw[this,ol,TensorProduct.add_tmul];exact w h1 h2)
  λp e=>(Finsupp.induction_linear (motive:=λcb=>P (.op ⟨.single p e⟩ ⊗ₜ ⟨cb⟩)) b.coeff
   (by have:(⟨0⟩:pf K V)=0:=rfl;dsimp[P];rw[this,TensorProduct.tmul_zero];exact k)
   (λu v h1 h2=>by
    have:(⟨u+v⟩:pf K V)=⟨u⟩+⟨v⟩:=rfl
    change P (_ ⊗ₜ ⟨u+v⟩);rw[this,TensorProduct.tmul_add];exact w h1 h2)
   λq j=>by
     have:(op (⟨.single p e⟩:pf K V)⊗ₜ[K](⟨.single q j⟩:pf K V))=
       (e*j)•bh (K:=K) p.2.2 q.2.2:=by
      rw[ps p e,ps q j,MulOpposite.op_smul,TensorProduct.tmul_smul,TensorProduct.smul_tmul',smul_smul,mul_comm j e];rfl
     simp only[P,this,hE,hF,s7,hb])
 exact TensorProduct.induction_on (motive:=P) r.unop k (λa b=>iL b a.unop.coeff) λ_ _=>w
def ai [zI V][zE V]{X Y:QB K V}
  (f:Hom X Y):toMod X⟶toMod Y:=
 let φ:a8 X→ₗ[K]a8 Y:=
  ⟨⟨λx=>⟨λu v=>f.p u v (x.val u v)⟩,
   λ_ _=>z5 a8.mk (z2 λ_ _=>s5 _ _ _)⟩,
   λ_ _=>z5 a8.mk (z2 λ_ _=>s7 _ _ _)⟩
 ModuleCat.ofHom ⟨φ.toAddHom,gg dP dP φ λ{a b c d} p q x=>
  z5 a8.mk<|z2 λu v=>by
   change f.p u v ((op (bh (K:=K) p q)•x).val u v)=(op (bh (K:=K) p q)•φ x).val u v;rw[fk,fk]
   by_cases h:a=u/\d=v
   ·
    rcases h with ⟨rfl,rfl⟩;simp only[and_self,↓reduceDIte]
    exact(f.P p d _).trans (z5 _ (f.Q q b _))
   · rw[s9 h,s9 h,t5]⟩
def m3[zI V][zE V]{X Y:QB K V}(e:d0 X Y):toMod X≅toMod Y:=
 ⟨ai e.hom,ai e.inv,
  ok (nM λ_=>z5 a8.mk (z2 λu v=>e.left_inv u v _)),
  ok (nM λ_=>z5 a8.mk (z2 λu v=>e.right_inv u v _))⟩
def cX {X Y:QB K V} (f:Hom X Y)
  (hf:∀u v,oN (f.p u v)):d0 X Y:=
 let e (u v:V):=nU (f.p u v) (hf u v)
 ⟨f,⟨λu v=>(e u v).symm.toLinearMap,
  λa v y=>(e _ v).injective<|((e _ v).apply_symm_apply _).trans<|((f.J a v _).trans (z5 (Y.L a v) ((e _ v).apply_symm_apply y))).symm,
  λa u y=>(e u _).injective<|((e u _).apply_symm_apply _).trans<|((f.G a u _).trans (z5 (Y.R a u) ((e u _).apply_symm_apply y))).symm⟩,
  λu v=>(e u v).symm_apply_apply,λu v=>(e u v).apply_symm_apply⟩
def cz[zB V][zG V]:QB K V:=
 ⟨λu v=>zR u v->K,λ_ _=>zJ,λ_ _=>zJ,
  λe _=>⟨⟨λf p=>∑W9,if e.toPath.comp W9=p then f W9 else 0,
    λ_ _=>z1 λ_=>by simp only[Pi.add_apply,<-x7];exact zC λ_ _=>by split_ifs <;> simp⟩,
    λ_ _=>z1 λ_=>by simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,q8];exact zC λ_ _=>by split_ifs <;> simp⟩,
  λe _=>⟨⟨λf p=>∑p1,if p1.cons e=p then f p1 else 0,
    λ_ _=>z1 λ_=>by simp only[Pi.add_apply,<-x7];exact zC λ_ _=>by split_ifs <;> simp⟩,
    λ_ _=>z1 λ_=>by simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,q8];exact zC λ_ _=>by split_ifs <;> simp⟩,
  λe1 e2 f=>z1 λp=>by
    dsimp only[LinearMap.coe_mk,AddHom.coe_mk];symm
    calc (∑q,if q.cons e2=p then ∑r,if e1.toPath.comp r=q then f r else 0 else 0)
      = ∑q,∑r,if q.cons e2=p/\e1.toPath.comp r=q then f r else 0:=
       zC λ_ _=>by split_ifs <;> simp[*]
     _=∑r,if (e1.toPath.comp r).cons e2=p then f r else 0:=
       Finset.sum_comm.trans<|zC λr _=>
        (aE (e1.toPath.comp r) _ λ_ h=>t6 λk=>h k.2.symm).trans (by simp)
     _=∑s,∑r,if e1.toPath.comp s=p/\r.cons e2=s then f r else 0:=
       (Finset.sum_comm.trans<|zC λr _=>
        (aE (r.cons e2) _ λ_ h=>t6 λk=>h k.2.symm).trans
         (by simp[Path.comp_cons])).symm
     _=_:=zC λ_ _=>by split_ifs <;> simp[*]⟩
lemma m2 [zI V][zE V]
  [zB V][zG V]:
  zN (toMod (cz (K:=K) (V:=V))≅regularBimodule K V):=by
 let _:t4 (w3 K V)ᵐᵒᵖ (pf K V):=(regularBimodule K V).isModule
 let invL:pf K V→ₗ[K]a8 (cz (K:=K) (V:=V)):=
  ⟨⟨λa=>⟨λu v p=>a.coeff ⟨u,v,p⟩⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩
 have hL:∀{x y z:V}(p:zR x y) (f:zR y z->K) (r:zR x z),
    (cz (K:=K)).l p z f r=∑m:zR y z,if p.comp m=r then f m else 0:=by
  intro x y z p;induction p with
  | nil=>
    intro f r;rw[l];symm
    exact(aE r _ λm h=>t6 λe=>h ((q9 m).symm.trans e)).trans (t7 (q9 r))
  | cons p e ih=>
    intro f r;rw[l];refine(ih ((cz (K:=K)).L e z f) r).trans ?_
    refine(zC (g:=λs=>∑m,
     if p.comp s=r/\e.toPath.comp m=s then f m else 0) λs _=>?_).trans
      (Finset.sum_comm.trans<|zC λm _=>
      (aE (e.toPath.comp m) _ λ_ h=>t6 λk=>h k.2.symm).trans<|by
       simp[<-Path.comp_assoc,Path.comp_toPath_eq_cons])
    have hs:(cz (K:=K)).L e z f s=∑m,if e.toPath.comp m=s then f m else 0:=rfl
    rw[hs];split_ifs <;> simp[*]
 have hR:∀{x y z:V}(q:zR y z) (f:zR x y->K) (r:zR x z),
    (cz (K:=K)).rP q x f r=∑m:zR x y,if m.comp q=r then f m else 0:=by
  intro x y z q;induction q with
  | nil=>
    intro f r;rw[rP];symm
    exact(aE r _ λ_ h=>t6 h).trans (t7 rfl)
  | @cons b' c' q e ih=>
    intro f r;rw[rP];refine(Finset.sum_congr (rfl:(univ:Finset (zR x b'))=_)
     λs _=>if_congr Iff.rfl (ih f s) rfl).trans ?_
    exact(zC (g:=λs=>∑m,if s.cons e=r/\m.comp q=s then f m else 0)
     λs _=>by by_cases hs:s.cons e=r <;> simp[hs]).trans
      (Finset.sum_comm.trans<|zC λm _=>
      (aE (m.comp q) _ λ_ h=>t6 λk=>h k.2.symm).trans (by simp;rfl))
 have hE:∀(c:K)(z:w3 K V) (a:pf K V),
    op (c•z)•a=c•(op z•a):=λc z a=>by
  change (regularBimoduleAlgHom K V (c•z)).unop a=c•(regularBimoduleAlgHom K V z).unop a
  rw[s7];rfl
 have a3:∀{ι:Type 1}[zI ι] (g:ι->pf K V) (w:pg V),
    (∑i,g i).coeff w=∑i,(g i).coeff w:=λg w=>
  s6 (mk' (λa:pf K V=>a.coeff w) λ_ _=>rfl) g univ
 have a0:=gg hE dP invL λ{s₁ t1 s2 t2} p q a=>
  z5 a8.mk<|z3 λu v r=>by
    have lhs:(op (bh (K:=K) p q)•a).coeff ⟨u,v,r⟩=
      (cT p*a*cT q).coeff ⟨u,v,r⟩:=rfl
    change (op (bh (K:=K) p q)•a).coeff ⟨u,v,r⟩=(op (bh (K:=K) p q)•invL a).val u v r
    refine lhs.trans ?_
    have heq:(cT p*a*cT q).coeff ⟨u,v,r⟩=
      ∑x,∑y,∑m:zR x y,
       (cT p*(a.coeff ⟨x,y,m⟩•cT m)*cT q).coeff ⟨u,v,r⟩:=by
     conv_lhs=>rw[e7 a]
     simp only[q8,Finset.sum_mul]
     rw[a3,p4];exact zC λx _=>p4 _
    have ht:∀x y (m:zR x y) (c:K),
      (cT (K:=K) p*(c•cT m)*cT q).coeff ⟨u,v,r⟩=
       if h1:t1=x then if h2:y=s2 then
        c*(cT (K:=K) ((p.comp (h1▸m)).comp (h2▸q))).coeff ⟨u,v,r⟩
       else 0 else 0:=λx y m c=>by
     rw[mul_smul_comm,p9]
     by_cases h1:t1=x
     ·
      subst h1;rw[s8 rfl,eR,s8 rfl];by_cases h2:y=s2
      · subst h2;rw[s8 rfl,eR,s8 rfl];rfl
      · rw[s9 h2,eR,s9 h2,smul_zero];rfl
     · rw[s9 h1,eR,s9 h1,zero_mul,smul_zero];rfl
    refine heq.trans ?_;simp_rw [ht]
    rw[aE t1 _ λx hx=>z8 λ_ _=>z8 λ_ _=>s9 (Ne.symm hx)]
    refine(zC λy _=>zC λm _=>s8 rfl).trans ?_
    rw[aE s2 _ λy hy=>z8 λ_ _=>s9 hy]
    refine(zC λm _=>s8 rfl).trans ?_
    have j:=z9 (fk (cz (K:=K)) p q (invL a) u v) r
    rw[j];by_cases huv:s₁=u/\t2=v
    ·
     rcases huv with ⟨rfl,rfl⟩;rw[s8 ⟨rfl,rfl⟩]
     refine(Eq.trans (hL p ((cz (K:=K)).rP q t1 ((invL a).val t1 s2)) r) ((zC λw _=>if_congr Iff.rfl (hR q ((invL a).val t1 s2) w) rfl).trans ?_)).symm
     calc _=∑w,∑m:zR t1 s2,
        if p.comp w=r/\m.comp q=w then a.coeff ⟨t1,s2,m⟩ else 0:=
        zC λw _=>by by_cases hw:p.comp w=r <;> simp[hw];rfl
      _=_:=Finset.sum_comm.trans<|zC λm _=>
        (aE (m.comp q) _ λ_ h=>t6 λk=>h k.2.symm).trans<|by
         rw[<-Path.comp_assoc]
         by_cases hr:(p.comp m).comp q=r
         · subst hr;simp[cT]
         ·
          rw[t6 λk=>hr k.1]
          change 0=a.coeff _*single _ (1:K) _
          rw[Finsupp.single_eq_of_ne' (qpath_eq_iff.not.mpr hr),mul_zero]
    ·
     rw[s9 huv];exact z8 λm _=>by
      change a.coeff _*single _ (1:K) _=0
      rw[Finsupp.single_eq_of_ne' λe=>huv ⟨nc e,nb e⟩,mul_zero]
 exact⟨(nU (R:=(w3 K V)ᵐᵒᵖ)
  (R₂:=(w3 K V)ᵐᵒᵖ) ⟨invL.toAddHom,a0⟩
  ⟨λa b h=>PathAlgebra.ext_coeff<|Finsupp.ext λ⟨u,v,r⟩=>
    z9 (z9 (z9 (z5 a8.val h) u) v) r,
   λx=>⟨⟨Finsupp.equivFunOnFinite.symm λq=>x.val q.1 q.2.1 q.2.2⟩,rfl⟩⟩).symm.toModuleIso⟩
def k4(X Y:QB K V):QB K V:=
 ⟨λu v=>X.S u v×Y.S u v,λ_ _=>zJ,λ_ _=>zJ,
  λe v=>(X.L e v).prodMap (Y.L e v),λe u=>(X.R e u).prodMap (Y.R e u),
  λe1 e2 x=>zP (X.C e1 e2 x.1) (Y.C e1 e2 x.2)⟩
def mF{Z X Y:QB K V}(f:Hom Z X)(g:Hom Z Y):Hom Z (k4 X Y):=
 ⟨λu v=>(f.p u v).prod (g.p u v),
  λe v x=>zP (f.J e v x) (g.J e v x),
  λe u x=>zP (f.G e u x) (g.G e u x)⟩
def gO{X Y Z:QB K V}(f:Hom X Z)(g:Hom Y Z):Hom (k4 X Y) Z:=
 ⟨λu v=>(f.p u v).coprod (g.p u v),
  λe v x=>(z6 (· + ·) (f.J e v x.1) (g.J e v x.2)).trans (s5 (Z.L e v) _ _).symm,
  λe u x=>(z6 (· + ·) (f.G e u x.1) (g.G e u x.2)).trans (s5 (Z.R e u) _ _).symm⟩
def gG{ι:Type 1}(F:ι->QB K V):QB K V:=
 ⟨λu v=>∀i,(F i).S u v,λ_ _=>zJ,λ_ _=>zJ,
  λe v=>⟨⟨λf i=>(F i).L e v (f i),λ_ _=>z1 λ_=>s5 _ _ _⟩,λ_ _=>z1 λ_=>s7 _ _ _⟩,
  λe u=>⟨⟨λf i=>(F i).R e u (f i),λ_ _=>z1 λ_=>s5 _ _ _⟩,λ_ _=>z1 λ_=>s7 _ _ _⟩,
  λe1 e2 f=>z1 λi=>(F i).C e1 e2 (f i)⟩
def aS{ι:Type 1}[zE ι](F:ι->QB K V)(i:ι):Hom (F i) (gG F):=
 ⟨λu v=>LinearMap.single K (λj=>(F j).S u v) i,
  λe v x=>z1 λj=>by
    by_cases h:j=i
    ·
     subst h;exact(r5 (M:=λk=>(F k).S _ v) j _).trans
      (z5 ((F j).L e v) (r5 (M:=λk=>(F k).S _ v) j x)).symm
    · exact(r6 (M:=λk=>(F k).S _ v) h _).trans ((z5 ((F j).L e v) (r6 (M:=λk=>(F k).S _ v) h x)).trans (t5 _)).symm,
  λe u x=>z1 λj=>by
    by_cases h:j=i
    ·
     subst h;exact(r5 (M:=λk=>(F k).S u _) j _).trans
      (z5 ((F j).R e u) (r5 (M:=λk=>(F k).S u _) j x)).symm
    ·
     exact(r6 (M:=λk=>(F k).S u _) h _).trans ((z5 ((F j).R e u) (r6 (M:=λk=>(F k).S u _) h x)).trans (t5 _)).symm⟩
def ct{ι:Type 1}(F:ι->QB K V)(i:ι):Hom (gG F) (F i):=⟨λ_ _=>LinearMap.proj i,λ_ _ _=>rfl,λ_ _ _=>rfl⟩
lemma hO{X:QB K V}{ι:Type*}(s:Finset ι)(g:ι->a8 X)(u v:V):(∑i∈s,g i).val u v=∑i∈s,(g i).val u v:=s6 (mk' (λx:a8 X=>x.val u v) λ_ _=>rfl) g s
lemma fu[zI V][zE V]{ι:Type 1}[Finite ι](F:ι->QB K V)(hF:∀i,Projective (toMod (F i))):Projective (toMod (gG F)):=by
 classical
 cases nonempty_fintype ι
 refine⟨λ{E X} f e he=>?_⟩
 choose g hg using λi=>@Projective.factors _ _ _ (hF i) _ _ (ai (aS F i)≫f) e he;refine⟨∑i,ai (ct F i)≫g i,ok<|nM λx=>?_⟩
 have hx:x=∑i,(ai (aS F i)).hom ((ai (ct F i)).hom x):=
  z5 a8.mk<|z3 λu v j=>by
   symm;refine(z9 (hO (X:=gG F) (univ:Finset ι) _ u v) j).trans ?_
   refine(r9 j (univ:Finset ι) _).trans ?_
   exact(r8 j (λi _ h=>
    r6 (M:=λk=>(F k).S u v) h.symm _)
    (λh=>absurd (mem_univ j) h)).trans (r5 j _)
 conv_rhs=>rw[hx]
 simp only[Preadditive.sum_comp,Category.assoc,hg,ModuleCat.hom_sum,LinearMap.sum_apply,ModuleCat.hom_comp,nN,s6]
def lV{X Y:QB K V}(f:Hom X Y):QB K V:=
 ⟨λu v=>ker (f.p u v),λ_ _=>zJ,λ_ _=>zJ,
  λe v=>(X.L e v).restrict λ_ hx=>by change f.p _ v (X.L e v _)=0;rw[f.J,nx hx,t5],
  λe u=>(X.R e u).restrict λ_ hx=>by change f.p u _ (X.R e u _)=0;rw[f.G,nx hx,t5],
  λe1 e2 x=>oq (X.C e1 e2 x.1)⟩
def cB{X Y:QB K V}(f:Hom X Y):QB K V:=
 ⟨λu v=>Y.S u v⧸range (f.p u v),
  λ_ _=>zJ,λ_ _=>zJ,
  λe v=>mapQ _ _ (Y.L e v) λ_ ⟨x,hx⟩=>⟨X.L e v x,(f.J e v x).trans (z5 _ hx)⟩,
  λe u=>mapQ _ _ (Y.R e u) λ_ ⟨x,hx⟩=>⟨X.R e u x,(f.G e u x).trans (z5 _ hx)⟩,
  λe1 e2 y=>Quotient.inductionOn' y λx=>z5 Submodule.Quotient.mk (Y.C e1 e2 x)⟩
def lW{X Y Z:QB K V}(g:Hom X Y)(f:Hom Y Z)(h:Hom.comp f g=Hom.zero X Z):QB K V:=cB (Y:=lV f) ⟨λu v=>(g.p u v).codRestrict _ λx=>z5 (λk:Hom X Z=>k.p u v x) h,λe v x=>oq (g.J e v x),λe u x=>oq (g.G e u x)⟩
end
section
variable {K V:Type}[Field K][Quiver.{1} V]
def bf{u:V}:∀{v:V},zR u v->PLift (u=v)⊕(Σ w:V,(u⟶w)×zR w v)
 | _,.nil=> .inl ⟨rfl⟩
 | _,.cons p e=>match bf p with
  | .inl ⟨h⟩=> .inr ⟨_,h▸e,.nil⟩
  | .inr ⟨x,e0,q⟩=> .inr ⟨x,e0,q.cons e⟩
def dl (u:V):(Σ v:V,zR u v)≃
  Unit⊕(Σ w:V,(u⟶w)×(Σ v:V,zR w v)) where
 toFun x:=match bf x.2 with
  | .inl _=> .inl ()
  | .inr ⟨w,e,q⟩=> .inr ⟨w,e,x.1,q⟩
 invFun | .inl ()=>⟨u,.nil⟩ | .inr ⟨_,e,v,q⟩=>⟨v,e.toPath.comp q⟩
 left_inv:=λ⟨_,p⟩=>by
  induction p with
  | nil=>simp[bf]
  | cons p e ih=>
   dsimp only[bf] at ih ⊢
   rcases hs:bf p with ⟨⟨⟩⟩ | ⟨x,e0,q⟩ <;> rw[hs] at ih
   · cases ih;rfl
   · cases eq_of_heq (Sigma.mk.inj ih).2;rfl
 right_inv x:=by
  rcases x with ⟨⟩ | ⟨w,e,v,q⟩;· simp[bf]
  suffices bf (e.toPath.comp q)= .inr ⟨w,e,q⟩ by dsimp only;rw[this]
  induction q with
  | nil=>rfl
  | cons q f ih=>simp only[Path.comp_cons,bf,ih]
lemma kD[zI V][zA V][zB V]{M:Type*}[AddCommMonoid M](u:V)(F:∀v:V,zR u v->M):(∑v,∑p:zR u v,F v p)=F u .nil+∑w,∑e:u⟶w,∑v,∑q:zR w v,F v (e.toPath.comp q):=by rw[(p4 (f:=λx: Σ v,zR u v=>F x.1 x.2)).symm,<-o3 (dl u).symm,o5,Fintype.sum_unique,p4];exact z5 (_ + ·) (zC λw _=>(o4 _).trans (zC λe _=>p4 (f:=λx: Σ v,zR w v=>F x.1 (e.toPath.comp x.2))))
def e9[zB V](X:QB K V):QB K V:=
 ⟨λr s=>∀W5,zR W5 r->X.S W5 s,λ_ _=>zJ,
  λ_ _=>zJ,λe _=>⟨⟨λf W5 p=>f W5 (p.cons e),λ_ _=>rfl⟩,λ_ _=>rfl⟩,
  λe _=>⟨⟨λf W5 p=>X.R e W5 (f W5 p),
    λ_ _=>z2 λ_ _=>s5 _ _ _⟩,
    λ_ _=>z2 λ_ _=>s7 _ _ _⟩,λ_ _ _=>rfl⟩
def e8[zB V](X:QB K V):QB K V:=
 ⟨λr s=>∀a:oX V,zR a.1 r->X.S a.2.1 s,λ_ _=>zJ,
  λ_ _=>zJ,λe _=>⟨⟨λf a p=>f a (p.cons e),λ_ _=>rfl⟩,λ_ _=>rfl⟩,
  λe _=>⟨⟨λf a p=>X.R e a.2.1 (f a p),
    λ_ _=>z2 λ_ _=>s5 _ _ _⟩,
    λ_ _=>z2 λ_ _=>s7 _ _ _⟩,λ_ _ _=>rfl⟩
def cj[zI V][zA V][zB V](X:QB K V):Hom (e8 X) (e9 X):=
 ⟨λ_ s=>⟨⟨λg W5 p=>(∑W7,∑e:W7⟶W5,g ⟨W7,W5,e⟩ (e.toPath.comp p)) -
       ∑W8,∑e:W5⟶W8,X.L e s (g ⟨W5,W8,e⟩ p),
     λa b=>z2 λW5 p=>by
       exact(z6 (· - ·) ((zC λ_ _=>o1).trans o1)
        ((zC λ_ _=>(zC λ_ _=>
         s5 (X.L _ s) _ _).trans o1).trans
         o1)).trans (sub_add_sub_comm _ _ _ _).symm⟩,
     λc a=>z2 λW5 p=>
       (z6 (· - ·) (Finset.smul_sum.trans (zC λ_ _=>oc)).symm
        ((zC λ_ _=>(zC λ_ _=>
         s7 (X.L _ s) c _).trans Finset.smul_sum.symm).trans
         Finset.smul_sum.symm)).trans (smul_sub c _ _).symm⟩,
  λc s g=>z2 λW5 p=>z5
    (· - ∑W8,∑e:W5⟶W8,X.L e s (g ⟨W5,W8,e⟩ (p.comp c.toPath)))
    (zC λW7 _=>zC λa _=>z5 (g ⟨W7,W5,a⟩) (a.toPath.comp_assoc p c.toPath)),
  λc _ g=>z2 λW5 p=>by
    change _-_=X.R c _ (_-_);simp only[r4,s6]
    exact z5 (_ - ·) (zC λ_ _=>zC λe _=>X.C e c (g ⟨W5,_,e⟩ p))⟩
def bX[zB V]{X Y:QB K V}(φ:Hom X Y):Hom (e9 X) (e9 Y):=
 ⟨λ_ s=>⟨⟨λf W5 p=>φ.p W5 s (f W5 p),
   λ_ _=>z2 λ_ _=>s5 _ _ _⟩,
   λ_ _=>z2 λ_ _=>s7 _ _ _⟩,
  λ_ _ _=>rfl,λe _ f=>z2 λW5 p=>φ.G e W5 (f W5 p)⟩
def d8[zB V]{X Y:QB K V}(φ:Hom X Y):Hom (e8 X) (e8 Y):=
 ⟨λ_ s=>⟨⟨λf a p=>φ.p a.2.1 s (f a p),
   λ_ _=>z2 λ_ _=>s5 _ _ _⟩,
   λ_ _=>z2 λ_ _=>s7 _ _ _⟩,
  λ_ _ _=>rfl,λe _ f=>z2 λa p=>φ.G e a.2.1 (f a p)⟩
lemma cV[zI V][zA V][zB V]{X Y:QB K V}(f:Hom X Y):(bX f).comp (cj X)=(cj Y).comp (d8 f):=
 Hom.ext λ_ s g=>z2 λW5 p=>by change f.p W5 s ((∑W7,∑e:W7⟶W5,g ⟨W7,W5,e⟩ (e.toPath.comp p)) - ∑W8,∑e:W5⟶W8,X.L e s (g ⟨W5,W8,e⟩ p))=_;simp only[r4,s6,f.J];rfl
def dr[zB V](X:QB K V):QB K V:=
 ⟨λr s=>∀W6,zR s W6->X.S r W6,λ_ _=>zJ,
  λ_ _=>zJ,λe _=>⟨⟨λf W6 q=>X.L e W6 (f W6 q),
    λ_ _=>z2 λ_ _=>s5 _ _ _⟩,
    λ_ _=>z2 λ_ _=>s7 _ _ _⟩,
  λe _=>⟨⟨λf W6 q=>f W6 (e.toPath.comp q),λ_ _=>rfl⟩,λ_ _=>rfl⟩,
  λ_ _ _=>rfl⟩
def dq[zB V](X:QB K V):QB K V:=
 ⟨λr s=>∀a:oX V,zR s a.2.1->X.S r a.1,λ_ _=>zJ,
  λ_ _=>zJ,λe _=>⟨⟨λf a q=>X.L e a.1 (f a q),
    λ_ _=>z2 λ_ _=>s5 _ _ _⟩,
    λ_ _=>z2 λ_ _=>s7 _ _ _⟩,
  λe _=>⟨⟨λf a q=>f a (e.toPath.comp q),λ_ _=>rfl⟩,λ_ _=>rfl⟩,
  λ_ _ _=>rfl⟩
def bq[zI V][zA V][zB V](X:QB K V):Hom (dq X) (dr X):=
 ⟨λr _=>⟨⟨λg W6 q=>(∑k,∑e:W6⟶k,g ⟨W6,k,e⟩ (q.cons e)) -
       ∑j,∑e:j⟶W6,X.R e r (g ⟨j,W6,e⟩ q),
     λa b=>z2 λW6 q=>
       (z6 (· - ·) ((zC λ_ _=>o1).trans o1)
        ((zC λ_ _=>(zC λ_ _=>
         s5 (X.R _ r) _ _).trans o1).trans
         o1)).trans (sub_add_sub_comm _ _ _ _).symm⟩,
     λc a=>z2 λW6 q=>
       (z6 (· - ·) (Finset.smul_sum.trans (zC λ_ _=>oc)).symm
        ((zC λ_ _=>(zC λ_ _=>
         s7 (X.R _ r) c _).trans Finset.smul_sum.symm).trans
         Finset.smul_sum.symm)).trans (smul_sub c _ _).symm⟩,
  λe _ g=>z2 λW6 q=>by
    change _-_=X.L e _ (_-_);simp only[r4,s6]
    exact z5 (_ - ·) (zC λ_ _=>zC λa _=>(X.C e a (g ⟨_,W6,a⟩ q)).symm),
  λc r g=>z2 λW6 q=>z5
    (· - ∑j,∑e:j⟶W6,X.R e r (g ⟨j,W6,e⟩ (c.toPath.comp q)))
    (zC λk _=>zC λa _=>z5 (g ⟨W6,k,a⟩) (c.toPath.comp_cons q a))⟩
def mG[zB V](X:QB K V):QB K V:=e9 (dr X)
def k7[zB V](X:QB K V):QB K V:=k4 (e8 (dr X)) (e9 (dq X))
def kK[zB V](X:QB K V):QB K V:=e8 (dq X)
def gn[zI V][zA V][zB V](X:QB K V):Hom (k7 X) (mG X):=gO (cj (dr X)) (bX (bq X))
def gI[zI V][zA V][zB V](X:QB K V):Hom (kK X) (k7 X):=mF (d8 (bq X)) (Hom.neg (cj (dq X)))
lemma ec[zI V][zA V][zB V](X:QB K V):Hom.comp (gn X) (gI X)=Hom.zero (kK X) (mG X):=
 Hom.ext λr s z=>by
  change (cj (dr X)).p r s _+(bX (bq X)).p r s (-_)=0;rw[r3,add_neg_eq_zero]
  exact z5 (λf:Hom _ _=>f.p r s z) (cV (bq X)).symm
def bY[zI V][zA V][zB V](X:QB K V):Fin 3->QB K V
 | ⟨0,_⟩=>cB (gn X)
 | ⟨1,_⟩=>lW (gI X) (gn X) (ec X)
 | ⟨2,_⟩=>lV (gI X)
lemma mY{α β M:Type*}[zI α][zI β][AddCommMonoid M](a:α)(b:β)(f:α->β->M)(h:∀x y,¬(x=a/\y=b)->f x y=0):(∑x,∑y,f x y)=f a b:=(aE a _ λx hx=>z8 λy _=>h x y (hx ∘ And.left)).trans (aE b _ λy hy=>h a y (hy ∘ And.right))
structure OppV (V:Type):Type where val:V
instance instQuiverOppV (V:Type)[Quiver.{1} V]:Quiver.{1} (OppV V):=⟨λa b=>b.1⟶a.1⟩
def dy(V:Type):V≃OppV V:=⟨OppV.mk,OppV.val,λ_=>rfl,λ⟨_⟩=>rfl⟩
instance instFintypeOppV {V:Type}[zI V]:zI (OppV V):= .ofEquiv V (dy V)
instance instDecEqOppV {V:Type}[zE V]:zE (OppV V):=λ⟨a⟩ ⟨b⟩=>decidable_of_iff (a=b) ⟨z5 OppV.mk,z5 OppV.val⟩
instance instFintypeHomOppV {V:Type}[Quiver.{1} V][h:∀u v:V,zI (u⟶v)](a b:OppV V):zI (a⟶b):=h b.1 a.1
def al{V:Type}[Quiver.{1} V]:∀{u v:V},zR u v->zR (OppV.mk v) (OppV.mk u)
 | _,_,.nil=> .nil | _,_,.cons p e=>(Quiver.Hom.toPath (V:=OppV V) e).comp (al p)
def a7{V:Type}[Quiver.{1} V]:∀{a b:OppV V},zR a b->zR b.1 a.1
 | _,_,.nil=> .nil | _,_,.cons p e=>(Quiver.Hom.toPath (V:=V) e).comp (a7 p)
lemma ff{V:Type}[Quiver.{1} V]{u v w:V}(p:zR u v)(q:zR v w):al (p.comp q)=(al q).comp (al p):=by induction q with | nil=>simp[al] | cons _ _ ih=>simp[al,ih,Path.comp_assoc]
lemma dk{V:Type}[Quiver.{1} V]{a b c:OppV V}(p:zR a b)(q:zR b c):a7 (p.comp q)=(a7 q).comp (a7 p):=by induction q with | nil=>simp[a7] | cons _ _ ih=>simp[a7,ih,Path.comp_assoc]
lemma ae{V:Type}[Quiver.{1} V]{u v:V}(p:zR u v):a7 (al p)=p:=by induction p with | nil=>simp[al,a7] | cons _ _ ih=>simp[al,dk,ih,a7,Quiver.Hom.toPath]
lemma aA{V:Type}[Quiver.{1} V]{a b:OppV V}(p:zR a b):al (a7 p)=p:=by induction p with | nil=>simp[al,a7] | cons _ _ ih=>simp[a7,ff,ih,al,Quiver.Hom.toPath]
def aI{V:Type}[Quiver.{1} V](a b:OppV V):zR b.1 a.1≃zR a b:=⟨al,a7,ae,aA⟩
instance instFintypePathOppV {V:Type}[Quiver.{1} V][zB V](a b:OppV V):zI (zR a b):= .ofEquiv _ (aI a b)
def gU{K V:Type}[Field K][Quiver.{1} V](X:QB K V):QB K (OppV V):=⟨λa b=>X.S b.1 a.1,λ_ _=>zJ,λ_ _=>zJ,λe b=>X.R e b.1,λe a=>X.L e a.1,λe1 e2 x=>(X.C e2 e1 x).symm⟩
end
section
variable {K V:Type}[Field K][Quiver.{1} V][Fintype V][DecidableEq V] [zB V][zG V]
abbrev iY(W5:V):=Σ u:V,zR u W5
abbrev ei(W6:V):=Σ v:V,zR W6 v
def aw(W:Type 1)[y0 W][t4 K W](W5 W6:V):QB K V:=
 ⟨λu v=>zR u W5->zR W6 v->W,λ_ _=>zJ,
  λ_ _=>zJ,
  λe _=>⟨⟨λf p q=>∑r,if e.toPath.comp r=p then f r q else 0,
    λ_ _=>z2 λ_ _=>by simp only[Pi.add_apply,<-x7];exact zC λ_ _=>by split_ifs <;> simp⟩,
    λ_ _=>z2 λ_ _=>by simp[Finset.smul_sum]⟩,
  λe _=>⟨⟨λf p q=>∑r,if r.cons e=q then f p r else 0,
    λ_ _=>z2 λ_ _=>by simp only[Pi.add_apply,<-x7];exact zC λ_ _=>by split_ifs <;> simp⟩,
    λ_ _=>z2 λ_ _=>by simp[Finset.smul_sum]⟩,
  λe1 e2 f=>z2 λp q=>by
    change (∑r,if e1.toPath.comp r=p then (∑s,if s.cons e2=q then f r s else 0) else 0)=
     ∑s,if s.cons e2=q then (∑r,if e1.toPath.comp r=p then f r s else 0) else 0
    have iz {ι}[zI ι] (P:Prop) [Decidable P] (g:ι->W):
     (if P then ∑i,g i else 0)=∑i,if P then g i else 0:=by split_ifs <;> simp
    exact((zC λ_ _=>iz ..).trans o8).trans
     (zC λ_ _=>(zC λ_ _=>by
      simp only[<-ite_and,and_comm]).trans (iz ..).symm)⟩
omit [Fintype V][DecidableEq V] in
lemma gh{W:Type 1}[y0 W][t4 K W]{W5 W6 a b c d:V}(p:zR a b)(q:zR c d):(∀(f:(aw (K:=
  K) W W5 W6).S b d) r s,(aw W W5 W6).l p d f r s=
   ∑x,if p.comp x=r then f x s else 0)/\
  ∀(g:(aw (K:=K) W W5 W6).S a c) r s,(aw W W5 W6).rP q a g r s=
   ∑x,if x.comp q=s then g r x else 0:=by
 refine⟨λf r s=>?_,λg r s=>?_⟩
 ·
  induction p generalizing r with
  | nil=>simp[l]
  | cons p e ih=>
   rw[l];exact(ih ((aw W W5 W6).L e d f) r).trans<|by
    change (∑x,if p.comp x=r then (∑y,if e.toPath.comp y=x then f y s else 0) else 0)=_
    have iz {ι}[zI ι] (P:Prop) [Decidable P] (g:ι->W):
     (if P then ∑i,g i else 0)=∑i,if P then g i else 0:=by split_ifs <;> simp
    exact(zC λ_ _=>(iz ..).trans (zC λ_ _=>
     (ite_and ..).symm)).trans<|Finset.sum_comm.trans (zC λx _=>(aE (e.toPath.comp x) _
     λ_ h=>t6 (h ∘ Eq.symm ∘ And.right)).trans (by simp[<-Path.comp_assoc]))
 ·
  induction q with
  | nil=>rw[rP];simp only[LinearMap.id_apply,Path.comp_nil];exact((aE s _ λ_ h=>t6 h).trans (t7 rfl)).symm
  | cons q e ih=>
   rw[rP];dsimp only[aw,LinearMap.comp_apply,LinearMap.coe_mk,AddHom.coe_mk]
   have iz {ι}[zI ι] (P:Prop) [Decidable P] (k:ι->W):
    (if P then ∑i,k i else 0)=∑i,if P then k i else 0:=by split_ifs <;> simp
   exact(zC λ_ _=>(if_congr Iff.rfl (ih ..) rfl).trans
    ((iz ..).trans (zC λ_ _=>(ite_and ..).symm))).trans<|
    Finset.sum_comm.trans (zC λx _=>(aE (x.comp q) _
    λ_ h=>t6 (h ∘ Eq.symm ∘ And.right)).trans (by simp;rfl))
def cGen{W:Type 1}[y0 W][t4 K W]{W5 W6:V}:W→ₗ[K]a8 (aw (K:=
   K) W W5 W6):=
 ⟨⟨λw=>⟨λu v p q=>if (⟨u,p⟩:iY W5)=⟨W5,.nil⟩/\
     (⟨v,q⟩:ei W6)=⟨W6,.nil⟩ then w else 0⟩,
   λx y=>z5 a8.mk<|z3 λu v p=>
     z1 λq=>by change _=(if _ then x else 0)+if _ then y else 0;split_ifs <;> simp only[t9]⟩,
  λc x=>z5 a8.mk<|z3 λu v p=>
    z1 λq=>by change _=c•if _ then x else 0;split_ifs <;> simp only[smul_zero]⟩
lemma jL{W:Type 1}[y0 W][t4 K W]{W5 W6:V}(a:iY W5)(b:ei W6)(w:W)(u v:V)(p:zR u W5)(q:zR W6 v):(op (bh (K:=
  K) a.2 b.2)•cGen (K:=K) w).val u v p q=
   if (⟨u,p⟩:iY W5)=a/\(⟨v,q⟩:ei W6)=b then w else 0:=by
 rcases a with ⟨a,p0⟩;rcases b with ⟨b,q0⟩;rw[fk]
 by_cases h:a=u/\b=v
 ·
  rcases h with ⟨rfl,rfl⟩;rw[s8 ⟨rfl,rfl⟩]
  refine((gh (K:=K) (W:=W) p0 q0).1 _ p q).trans ?_
  simp_rw [(gh (.nil:zR W5 W5) q0).2 ((cGen w).val W5 W6) _ q];dsimp[cGen];simp only[Sigma.mk.injEq,true_and,heq_eq_eq]
  rw[aE .nil _ λx hx=>by
   by_cases g:p0.comp x=p
   · rw[t7 g];exact z8 λ_ _=>by simp only[hx,false_and,↓reduceIte,ite_self]
   · exact t6 g,Path.comp_nil]
  by_cases hp:p0=p
  ·
   subst hp;simp only[↓reduceIte,true_and]
   exact(aE .nil _ λ_ k=>by simp only[k,↓reduceIte,ite_self]).trans
    (by simp[eq_comm])
  · simp[hp,Ne.symm hp]
 · rw[s9 h,t6 λ⟨g1,g2⟩=>h ⟨(z5 Sigma.fst g1).symm,(z5 Sigma.fst g2).symm⟩];rfl
omit [zB V][zG V] in
lemma f4{a₁ b1 w c a₂ j e d2:V}(p1:zR a₁ b1)(q1:zR w c)(W9:zR a₂ j)(k:zR e d2):bh (K:=
  K) p1 q1*bh W9 k=
   if h:j=a₁/\c=e then bh (W9.comp (h.1▸p1)) (q1.comp (h.2▸k)) else 0:=by
 dsimp[bh];rw[<-MulOpposite.op_mul,eR,eR]
 by_cases h1:j=a₁ <;> by_cases h2:c=e <;> [subst h1 h2;simp[h1,h2];simp[h1,h2];simp[h1,h2]]
 simp
def fm {W:Type 1}[y0 W][t4 K W]{W5 W6:V}
  {E:ModuleCat.{1} (w3 K V)ᵐᵒᵖ} (ψ:W →+ E)
  (hs:∀(c:K) w,ψ (c•w)=op (algebraMap K (w3 K V) c)•ψ w)
  (_:∀w,op (bh (K:=K) (.nil:zR W5 W5) (.nil:zR W6 W6))•ψ w=ψ w):toMod (aw (K:=K) W W5 W6)⟶E:=
 let _:t4 K E:=Module.compHom E (algebraMap K (w3 K V)ᵐᵒᵖ)
 let φ:a8 (aw (K:=K) W W5 W6)→ₗ[K]E:=
  ⟨⟨λx=>∑a:iY W5,∑b:ei W6,op (bh (K:=K) a.2 b.2)•ψ (x.val a.1 b.1 a.2 b.2),
    λ_ _=>by
     simp only[<-x7];exact zC λ_ _=>
     zC λ_ _=>by change _•ψ (_+_)=_;rw[s5,smul_add]⟩,
   λc x=>by
    change (∑a:iY W5,∑b:ei W6,op (bh (K:=K) a.2 b.2)•ψ (c•x.val a.1 b.1 a.2 b.2))=op (algebraMap K (w3 K V) c)•∑a:iY W5,∑b:ei W6,op (bh (K:=K) a.2 b.2)•ψ (x.val a.1 b.1 a.2 b.2)
    simp only[Finset.smul_sum];exact zC λ_ _=>zC λ_ _=>by
     rw[hs,<-mul_smul,<-mul_smul,<-MulOpposite.op_mul,<-om,p7]⟩
 ModuleCat.ofHom ⟨φ.toAddHom,gg dP
  (λc z (y:E)=>by
        change op (c•z)•y=op (algebraMap K (w3 K V) c)•_
        rw[<-mul_smul,<-MulOpposite.op_mul,<-Algebra.commutes,<-Algebra.smul_def])
  φ λ{s₁ t1 s2 t2} p1 q1 x=>by
    change (∑a:iY W5,∑b:ei W6,_)=op (bh (K:=K) p1 q1)•∑a:iY W5,∑b:ei W6,_;simp only[Finset.smul_sum,<-mul_smul,<-MulOpposite.op_mul,f4,fk,Fintype.sum_sigma]
    conv_rhs=>
     rw[aE t1 _ λ_ h=>z8 λ_ _=>z8 λ_ _=>
      z8 λ_ _=>by exact(z5 (· • ψ _) (by rw[s9 (h.symm ∘ And.left),MulOpposite.op_zero])).trans (zero_smul (w3 K V)ᵐᵒᵖ _)]
     arg 2;ext;rw[aE s2 _ λ_ h=>z8 λ_ _=>by
      exact(z5 (· • ψ _) (by rw[s9 (h ∘ And.right),MulOpposite.op_zero])).trans (zero_smul (w3 K V)ᵐᵒᵖ _)]
    conv_lhs=>
     rw[aE s₁ _ λ_ h=>z8 λ_ _=>z8 λ_ _=>
      z8 λ_ _=>by rw[s9 (h ∘ Eq.symm ∘ And.left)];change _•ψ 0=0;simp]
     arg 2;ext;rw[aE t2 _ λ_ h=>z8 λ_ _=>by
      rw[s9 (h ∘ Eq.symm ∘ And.right)];change _•ψ 0=0;simp]
    have e (p':zR s₁ W5) (q':zR W6 t2):
      op (bh (K:=K) p' q')•ψ ((if h:s₁=s₁/\t2=t2 then h.1▸h.2▸
       (aw W W5 W6).l p1 t2 ((aw W W5 W6).rP q1 t1 (x.val t1 s2)) else 0) p' q')=
      ∑W9,∑q2,if p1.comp W9=p'/\q2.comp q1=q' then
       op (bh (K:=K) p' q')•ψ (x.val t1 s2 W9 q2) else 0:=by
     rw[s8 ⟨rfl,rfl⟩];change _•ψ ((aw W W5 W6).l p1 t2 _ p' q')=_
     rw[(gh p1 q1).1,s6,oc]
     refine zC λW9 _=>?_
     by_cases h:p1.comp W9=p' <;> simp only[h,true_and,false_and,↓reduceIte,
      p3,t5,smul_zero]
     rw[(gh (.nil:zR t1 t1) q1).2,s6,oc]
     exact zC λ_ _=>by split_ifs <;> simp
    refine(zC λp' _=>zC λq' _=>e p' q').trans<|
     ((zC λ_ _=>o8).trans<|Finset.sum_comm.trans<|
     zC λ_ _=>(zC λ_ _=>o8).trans o8).trans<|zC λW9 _=>zC λq2 _=>
     (mY (p1.comp W9) (q2.comp q1) _ λ_ _ h=>t6 λk=>h ⟨k.1.symm,k.2.symm⟩).trans
      (by rw[t7 ⟨rfl,rfl⟩,s8 ⟨rfl,rfl⟩])⟩
lemma fA{W:Type 1}[y0 W][t4 K W]{W5 W6:V}{E:ModuleCat.{1} (w3 K V)ᵐᵒᵖ}(ψ:W →+ E)(hs hi)(w:W):(fm (W5:=
  W5) (W6:=W6) ψ hs hi).hom (cGen w)=ψ w:=
 (mY ⟨W5,.nil⟩ ⟨W6,.nil⟩ _ λ⟨_,_⟩ ⟨_,_⟩ h=>by
  change _•ψ (if _ then w else 0)=0;rw[t6 h,t5,smul_zero]).trans
   (by dsimp[cGen];rw[if_pos ⟨rfl,rfl⟩];exact hi w)
lemma kg {W:Type 1}[y0 W][t4 K W]{W5 W6:V}
  {E:ModuleCat.{1} (w3 K V)ᵐᵒᵖ}{f g:toMod (aw (K:=K) W W5 W6)⟶E}
  (h:∀w,f.hom (cGen w)=g.hom (cGen w)):f=g:=
 ok<|nM λx=>by
  have hx:x=∑a:iY W5,∑b:ei W6,op (bh a.2 b.2)•cGen (x.val a.1 b.1 a.2 b.2):=
   z5 a8.mk<|z4 λu v p q=>by
    let ev:=mk' (λz:a8 (aw (K:=K) W W5 W6)=>z.val u v p q) λ_ _=>rfl
    symm;refine((s6 ev ..).trans<|Finset.sum_congr rfl λa _=>(s6 ev ..).trans<|
     zC λb _=>jL a b _ u v p q).trans<|
     (mY (⟨u,p⟩:iY W5) (⟨v,q⟩:ei W6) _ λ_ _ k=>t6 λe=>k ⟨e.1.symm,e.2.symm⟩).trans
      (t7 ⟨rfl,rfl⟩)
  have hs (k:toMod (aw (K:=K) W W5 W6)⟶E):k.hom x=
    ∑a:iY W5,∑b:ei W6,op (bh a.2 b.2)•k.hom (cGen (x.val a.1 b.1 a.2 b.2)):=
   (z5 k.hom hx).trans<|(s6 k.hom.toAddMonoidHom ..).trans<|Finset.sum_congr rfl λ_ _=>(s6 k.hom.toAddMonoidHom ..).trans<|Finset.sum_congr rfl λ_ _=>s7 k.hom ..
  simp only[hs,h]
lemma lK{W:Type 1}[y0 W][t4 K W]{W5 W6:V}(w:W):op (bh (K:=
  K) (.nil:zR W5 W5) (.nil:zR W6 W6))•cGen (K:=K) (W5:=W5) (W6:=W6) w=cGen w:=
 z5 a8.mk<|z4 λ_ _ _ _=>jL ⟨W5,.nil⟩ ⟨W6,.nil⟩ w _ _ _ _
lemma eO (W:Type 1) [y0 W][t4 K W]
  [zF K W] (W5 W6:V):
  Projective (toMod (aw (K:=K) W W5 W6)):=⟨λ{E _} f e he=>by
 let b:=Module.finBasis K W
 let aM (c:K):=op (algebraMap K (w3 K V) c)
 let e0:=op (bh (K:=K) (.nil:zR W5 W5) (.nil:zR W6 W6))
 choose y hy using λi=>((ModuleCat.epi_iff_surjective e).mp he) (f.hom (cGen (b i)))
 let ψ:W →+ E:=mk' (λw=>∑i,aM (b.repr w i)•(e0•y i)) λ_ _=>by simp only[aM,s5,Finsupp.coe_add,Pi.add_apply,MulOpposite.op_add,add_smul,x7]
 refine⟨fm ψ
  (λc w=>by
       simp only[ψ,AddMonoidHom.mk'_apply,Finset.smul_sum,s7,
       Finsupp.smul_apply,pb,mul_comm c,aM,map_mul,om,mul_smul])
  (λw=>by
     simp only[ψ,AddMonoidHom.mk'_apply,Finset.smul_sum];refine zC λi _=>?_
     have k:e0*e0=e0:=by dsimp only[e0];rw[<-MulOpposite.op_mul,f4,dif_pos ⟨rfl,rfl⟩];rfl
     rw[<-mul_smul];change (e0*aM (b.repr w i))•_=_
     exact(z5 (· • (e0•y i)) (z5 op (p7 (b.repr w i) (bh (K:=K) (.nil:zR W5 W5) (.nil:zR W6 W6))))).trans ((mul_smul ..).trans (z5 _ ((mul_smul e0 e0 _).symm.trans (z5 (· • y i) k))))),
  kg λw=>?_⟩
 change e.hom ((fm ψ _ _).hom _)=_;rw[fA]
 have j (i):e.hom (aM (b.repr w i)•(e0•y i))=f.hom (cGen (b.repr w i•b i)):=by
  exact(e.hom.map_smul ..).trans<|(z5 (aM (b.repr w i) • ·) ((e.hom.map_smul ..).trans
   (z5 (e0 • ·) (hy i)))).trans<|(z5 (aM (b.repr w i) • ·) ((f.hom.map_smul e0 _).symm.trans (z5 f.hom (lK _)))).trans<|
   (f.hom.map_smul ..).symm.trans<|z5 f.hom<|(bZ ..).trans (cGen.map_smul ..).symm
 exact(s6 e.hom.toAddMonoidHom ..).trans<|(Finset.sum_congr rfl λi _=>j i).trans<|(s6 f.hom.toAddMonoidHom ..).symm.trans<|z5 f.hom<|(s6 cGen.toAddMonoidHom ..).symm.trans<|z5 cGen (b.sum_repr w)⟩
def aF(x y:pg V):w3 K V→ₗ[K]K:=
 TensorProduct.lift<|LinearMap.mk₂ K (λa b=>a.unop.1 x*b.1 y)
  (λ_ _ _=>add_mul ..) (λ_ _ _=>mul_assoc ..)
  (λ_ _ _=>mul_add ..) (λ_ _ _=>mul_left_comm ..)
omit [zB V] in
lemma cl(x y x' y':pg V):aF (K:=
  K) x y (bh x'.2.2 y'.2.2)=if x'=x/\y'=y then 1 else 0:=by
 change single x' (1:K) x*single y' 1 y=_
 simp only[Finsupp.single_apply];split_ifs <;> simp_all
omit [zG V] in
lemma ja(z:w3 K V):z=∑x:pg V,∑y:pg V,aF x y z•bh x.2.2 y.2.2:=
 TensorProduct.induction_on z (by simp) (λa b=>by
  conv_lhs=>rw[<-a.op_unop,e7 a.unop,e7 b]
  have hop (f:pg V->pf K V):op (∑q,f q)=∑q,op (f q):=
   s6 (mk' op ol) f _
  simp only[hop,MulOpposite.op_smul,TensorProduct.sum_tmul,TensorProduct.tmul_sum,TensorProduct.tmul_smul,TensorProduct.smul_tmul',oc,smul_smul]
  exact Finset.sum_comm.trans (zC λ_ _=>
   zC λ_ _=>by rw[mul_comm];rfl))
  λ_ _ h1 h2=>by simp only[s5,add_smul,x7,<-h1,<-h2]
lemma lp{W5 W6:V}(a:ei W5)(b:iY W6){s₁ c s2 e:V}(p1:zR s₁ c)(j:zR s2 e)(z:w3 K V):aF ⟨W5,a.1,a.2⟩ ⟨b.1,W6,b.2⟩ (bh p1 j*z)=∑W9:zR W5 s₁,∑q2:zR e W6,if (⟨W5,c,W9.comp p1⟩:pg V)=⟨W5,a.1,a.2⟩/\ (⟨s2,W6,j.comp q2⟩:pg V)=⟨b.1,W6,b.2⟩ then aF ⟨W5,s₁,W9⟩ ⟨e,W6,q2⟩ z else 0:=by
 conv_lhs=>rw[ja z]
 simp only[q8,mul_smul_comm,s6,s7,smul_eq_mul,f4,Fintype.sum_sigma]
 rw[aE W5 _ λu h=>z8 λ_ _=>z8 λ_ _=>
  z8 λ_ _=>z8 λ_ _=>z8 λ_ _=>by
   split_ifs with k <;> [rcases k with ⟨rfl,rfl⟩;simp]
   rw[cl _ _ ⟨u,c,_⟩ ⟨s2,_,_⟩,t6 (h ∘ nc ∘ And.left),mul_zero],
  aE s₁ _ λ_ h=>by simp[h]]
 refine zC λW9 _=>?_
 rw[aE e _ λ_ h=>by
  simp[h.symm],aE W6 _ λv h=>z8 λq2 _=>by
  rw[s8 ⟨rfl,rfl⟩,cl _ _ ⟨W5,c,W9.comp p1⟩ ⟨s2,v,j.comp q2⟩,t6 (h ∘ nb ∘ And.right),mul_zero]]
 exact zC λq2 _=>by rw[s8 ⟨rfl,rfl⟩,cl _ _ ⟨W5,c,W9.comp p1⟩ ⟨s2,W6,j.comp q2⟩];split_ifs <;> simp
lemma lo{W7 c W5 W6:V}(a:ei W7)(b:iY c)(pL:zR W7 W5)(qR:zR W6 c)(z:w3 K V):aF ⟨W7,a.1,a.2⟩ ⟨b.1,c,b.2⟩ (z*bh pL qR)=∑p0:zR W5 a.1,∑e:zR b.1 W6,if pL.comp p0=a.2/\e.comp qR=b.2 then aF ⟨W5,a.1,p0⟩ ⟨b.1,W6,e⟩ z else 0:=by
 conv_lhs=>rw[ja z]
 simp only[Finset.sum_mul,smul_mul_assoc,s6,s7,smul_eq_mul,f4,Fintype.sum_sigma]
 rw[aE W5 _ λ_ h=>by
  simp[h.symm],aE a.1 _ λr h=>z8 λ_ _=>
  z8 λ_ _=>z8 λ_ _=>z8 λ_ _=>by
   split_ifs with k <;> [rcases k with ⟨_,rfl⟩;simp]
   rw[cl _ _ ⟨W7,r,_⟩ ⟨_,c,_⟩,t6 (h ∘ nb ∘ And.left),mul_zero]]
 refine zC λp0 _=>?_
 rw[aE b.1 _ λs h=>z8 λ_ _=>z8 λ_ _=>by
   split_ifs with k <;> [rcases k with ⟨_,rfl⟩;simp]
   rw[cl _ _ ⟨W7,a.1,_⟩ ⟨s,c,_⟩,t6 (h ∘ nc ∘ And.right),mul_zero],
  aE W6 _ λ_ h=>by simp[h]]
 exact zC λe _=>by
  rw[s8 ⟨rfl,rfl⟩,cl _ _ ⟨W7,a.1,pL.comp p0⟩ ⟨b.1,c,e.comp qR⟩]
  simp only[qpath_eq_iff];split_ifs <;> simp_all
def du(W:Type 1)[y0 W][t4 K W](W5 W6:V):QB K V:=
 ⟨λr s=>zR W5 r->zR s W6->W,λ_ _=>zJ,
  λ_ _=>zJ,
  λe _=>⟨⟨λg p q=>g (p.cons e) q,λ_ _=>rfl⟩,λ_ _=>rfl⟩,
  λe _=>⟨⟨λg p q=>g p (e.toPath.comp q),λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_ _ _=>rfl⟩
abbrev bG(z:oQ K V):EnvelopingAlgebra K V:=z
omit [zB V][zG V] in
lemma kF(c:K)(y:oQ K V):bG (algebraMap K (w3 K V)ᵐᵒᵖ c•y)=c•bG y:=(p7 c (bG y)).symm.trans (p8 c (bG y)).symm
def cg {W:Type 1}[y0 W][t4 K W]{W5 W6:V}(g:a8 (du (K:=
  K) W W5 W6))
  (φ:toMod (aw (K:=K) W W5 W6)⟶oQ K V):K:=
 ∑a:ei W5,∑b:iY W6,aF ⟨W5,a.1,a.2⟩ ⟨b.1,W6,b.2⟩ (bG (φ.hom (cGen (g.val a.1 b.1 a.2 b.2))))
def da{W:Type 1}[y0 W][t4 K W]{W5 W6:V}(μ:W→ₗ[K]K)(a:ei W5)(b:iY W6):toMod (aw (K:=
  K) W W5 W6)⟶oQ K V:=
 fm (E:=oQ K V)
  (mk' (λw=>μ w•bh (K:=K) a.2 b.2) λ_ _=>(z5 (· • bh (K:=K) a.2 b.2) (μ.map_add ..)).trans (add_smul ..))
  (λc w=>by
     change μ (c•w)•bh (K:=K) a.2 b.2=(μ w•bh a.2 b.2)*algebraMap K _ c
     exact(z5 (· • bh (K:=K) a.2 b.2) (μ.map_smul c w)).trans ((mul_smul c (μ w) _).trans ((Algebra.smul_def c (μ w•bh (K:=K) a.2 b.2)).trans (p7 c _))))
  λw=>by change ((μ w•bh (K:=K) a.2 b.2)*bh .nil .nil:w3 K V)=_;rw[p9,f4,s8 ⟨rfl,rfl⟩];simp only[q9,Path.comp_nil];rfl
lemma h8{W:Type 1}[y0 W][t4 K W]{W5 W6:V}{E:ModuleCat.{1} (w3 K V)ᵐᵒᵖ}(ψ:W →+ E)(hs hi)(x):(fm (W5:=W5) (W6:=W6) ψ hs hi).hom x=∑a:iY W5,∑b:ei W6,op (bh (K:=K) a.2 b.2)•ψ (x.val a.1 b.1 a.2 b.2):=rfl
omit [zB V][zG V] in
lemma iE{X:ModuleCat.{1} (w3 K V)ᵐᵒᵖ}(φ:X⟶oQ K V)(z:w3 K V)(x:X):bG (φ.hom (op z•x))=bG (φ.hom x)*z:=φ.hom.map_smul (.op z) x
lemma mod_sum_hom.{u}{R:Type 1}[Ring R]{X Y:ModuleCat.{1} R}{ι:Type u}[zI ι]:(∀(φ:X⟶Y)(f:ι->X),φ.hom (∑i,f i)=∑i,φ.hom (f i))/\ (∀(k:ι->(X⟶Y)) (x:X),(∑j,k j).hom x=∑j,(k j).hom x):=
 ⟨λφ f=>s6 φ.hom f _,λk x=>by rw[ModuleCat.hom_sum,LinearMap.sum_apply]⟩
def mK{A B:ModuleCat.{1} (w3 K V)ᵐᵒᵖ}(f:A⟶B):oS K V A 0⟶oS K V B 0:=ModuleCat.ofHom ⟨⟨fun Λ=>⟨Λ.1.comp ((Ext.mk₀ f).precompOfLinear K _ (t8 0))⟩,λ_ _=>rfl⟩,λ_ Λ=>z5 pe<|nM λα=>z5 Λ.1 (Ext.comp_assoc _ α _ (t8 0) (t9 0) (t8 0))⟩
open Classical in
omit [zG V] in
lemma mB{W5 W6:V}(z:w3 K V):z*bh (K:=
  K) (.nil:zR W5 W5) (.nil:zR W6 W6)=
   ∑a:ei W5,∑c:iY W6,aF ⟨W5,a.1,a.2⟩ ⟨c.1,W6,c.2⟩ z•bh a.2 c.2:=by
 conv_lhs=>rw[ja z]
 simp only[Finset.sum_mul,smul_mul_assoc,Fintype.sum_sigma,f4]
 rw[aE W5 _ λ_ h=>z8 λ_ _=>z8 λ_ _=>
  z8 λ_ _=>z8 λ_ _=>z8 λ_ _=>
   by rw[s9 (h ∘ Eq.symm ∘ And.left),smul_zero]]
 exact zC λr _=>zC λp _=>zC
  λs _=>(aE W6 _ λ_ h=>z8 λ_ _=>by
   rw[s9 (h ∘ And.right),smul_zero]).trans (zC λq _=>by
    rw[s8 ⟨rfl,rfl⟩];simp only[q9];rfl)
lemma kM{W:Type 1}[y0 W][t4 K W]{W5 W6:V}(k:K)(μ:W→ₗ[K]K)(a:ei W5)(d:iY W6)(x):(da (k•μ) a d).hom x=algebraMap K (w3 K V)ᵐᵒᵖ k•(da μ a d).hom x:=by
 refine Eq.trans ?_ (kF k _).symm
 refine(z5 bG (h8 _ _ _ x)).trans (Eq.trans ?_ (z5 (k•bG ·) (h8 _ _ _ x)).symm)
 have ss {α:Type 1}[zI α] (f:α->w3 K V):∑i,k•f i=k•∑i,f i:=
  Finset.smul_sum.symm
 refine Eq.trans (zC λp _=>Eq.trans (zC λq _=>?_) (ss _)) (ss _)
 change ((k*μ _)•bh (K:=K) a.2 d.2)*bh p.2 q.2=k•((μ _•bh a.2 d.2)*bh p.2 q.2)
 rw[mul_smul,p9,p9]
lemma fB{W:Type 1}[y0 W][t4 K W]{W5 W6:V}(μ:W→ₗ[K]K)(a:ei W5)(b:iY W6)(w:W):bG ((da μ a b).hom (cGen w))=μ w•bh a.2 b.2:=fA _ _ _ w
lemma ks {W:Type 1}[y0 W][t4 K W]{W5 W6:V}
  {ι:Type*}[zI ι] (b:Module.Basis ι K W)
  (φ:toMod (aw (K:=K) W W5 W6)⟶oQ K V):
  φ=∑a:ei W5,∑c:iY W6,∑i,da (aF ⟨W5,a.1,a.2⟩ ⟨c.1,W6,c.2⟩ (bG (φ.hom (cGen (b i))))•b.coord i) a c:=
 kg λw=>by
 change bG (φ.hom (cGen w))=bG _
 have h1:bG (φ.hom (cGen w))=bG (φ.hom (cGen w)) *
   bh (.nil:zR W5 W5) (.nil:zR W6 W6):=
  (z5 (λz=>bG (φ.hom z)) (lK w).symm).trans (iE φ _ _)
 have e:bG (φ.hom (cGen w))=∑i,bG (φ.hom (cGen (b.repr w i•b i))):=
  (z5 (λz=>bG (φ.hom (cGen z))) (b.sum_repr w).symm).trans<|(z5 (λz=>bG (φ.hom z)) (s6 cGen ..)).trans (mod_sum_hom.1 φ _)
 let g (a:ei W5) (c:iY W6) (i:ι):=
  da (aF ⟨W5,a.1,a.2⟩ ⟨c.1,W6,c.2⟩ (bG (φ.hom (cGen (b i))))•b.coord i) a c
 rw[h1,e,o7]
 refine Eq.trans ?_ ((mod_sum_hom.2 (λa:ei W5=>∑c:iY W6,∑i:ι,g a c i) (cGen w)).trans<|zC λa _=>(mod_sum_hom.2 (λc:iY W6=>∑i:ι,g a c i) (cGen w)).trans<|zC λc _=>mod_sum_hom.2 (g a c) (cGen w)).symm
 refine Eq.trans ?_ ((zC λa _=>o8 (f:=λc i=>bG ((g a c i).hom (cGen w)))).trans (o8 (f:=λa i=>∑c,bG ((g a c i).hom (cGen w))))).symm
 refine zC λi _=>?_
 have:bG (φ.hom (cGen (b.repr w i•b i)))=b.repr w i•bG (φ.hom (cGen (b i))):=
  ((z5 (λz=>bG (φ.hom z)) ((cGen.map_smul ..).trans (bZ ..).symm)).trans (iE φ _ _)).trans ((p7 _ _).symm.trans (p8 ..).symm)
 rw[this,p9,mB,oc]
 refine zC λa _=>(oc ..).trans (zC λc _=>?_)
 rw[fB,nT,b.coord_apply,smul_eq_mul,smul_smul,mul_comm]
lemma lQ {W:Type 1}[y0 W][t4 K W]{W5 W6 s₁ t1 s2 j:V}(p1:zR s₁ t1) (q1:zR s2 j) (g:a8 (du (K:=
  K) W W5 W6))
  (φ:toMod (aw (K:=K) W W5 W6)⟶oQ K V):
  cg (op (bh (K:=K) p1 q1)•g) φ=
   cg g (φ≫envLeftMulEnd K V (bh p1 q1)):=by
 have hL {x y} (p:zR x y) (f:(du (K:=K) W W5 W6).S y j) (r):
   (du W W5 W6).l p j f r=f (r.comp p):=by
  induction p with
  | nil=>rw[l];rfl
  | cons p e ih=>rw[l];exact(ih _).trans (z5 f rfl)
 have hR {x y} (q:zR x y) (f:(du (K:=K) W W5 W6).S t1 x) (r s):
   (du W W5 W6).rP q t1 f r s=f r (q.comp s):=by
  induction q with
  | nil=>rw[rP];simp only[LinearMap.id_apply,q9]
  | cons q e ih=>rw[rP];exact(ih _).trans (z5 (f r) (Path.comp_assoc q e.toPath s).symm)
 dsimp only[cg];simp only[fk,Fintype.sum_sigma]
 rw[aE s₁ _ λ_ h=>z8 λ_ _=>z8 λ_ _=>
  z8 λ_ _=>by
   rw[s9 (h ∘ Eq.symm ∘ And.left)];exact(z5 (aF _ _) ((z5 φ.hom cGen.map_zero).trans φ.hom.map_zero)).trans (t5 _)]
 refine(zC λp _=>(aE j _ λ_ h=>z8 λ_ _=>by
  rw[s9 (h ∘ Eq.symm ∘ And.right)];exact(z5 (aF _ _) ((z5 φ.hom cGen.map_zero).trans φ.hom.map_zero)).trans (t5 _)).trans
   (zC λq _=>by
   have hd:(if h:s₁=s₁/\j=j then h.1▸h.2▸(du (K:=K) W W5 W6).l p1 j
     ((du W W5 W6).rP q1 t1 (g.val t1 s2)) else 0) p q=
    g.val t1 s2 (p.comp p1) (q1.comp q):=
    (z9 (z9 (s8 (⟨rfl,rfl⟩:s₁=s₁/\j=j)) p) q).trans<|(z9 (hL p1 ((du (K:=K) W W5 W6).rP q1 t1 (g.val t1 s2)) p) q).trans (hR q1 (g.val t1 s2) (p.comp p1) q)
   exact z5 (λw=>aF ⟨W5,s₁,p⟩ ⟨j,W6,q⟩ (bG (φ.hom (cGen w)))) hd)).trans ?_
 symm
 refine(zC λr _=>zC λp _=>zC λs _=>zC λq _=>lp ⟨r,p⟩ ⟨s,q⟩ p1 q1 (bG (φ.hom (cGen (g.val r s p q))))).trans ?_
 rw[aE t1 _ λ_ h=>z8 λ_ _=>z8 λ_ _=>z8 λ_ _=>z8 λ_ _=>z8 λ_ _=>t6 (h ∘ Eq.symm ∘ nb ∘ And.left)]
 refine(zC λp _=>aE s2 _ λ_ h=>z8 λ_ _=>z8 λ_ _=>z8 λ_ _=>t6 (h ∘ Eq.symm ∘ nc ∘ And.right)).trans ?_
 have sc4 {A B C D:Type 1}[zI A][zI B][zI C][zI D] (k:A->B->C->D->K):
   (∑a,∑b,∑c,∑d,k a b c d)=∑c,∑d,∑a,∑b,k a b c d:=by
  rw[Finset.sum_comm];conv_lhs=>arg 2;ext;rw[Finset.sum_comm]
  exact Finset.sum_comm.trans<|zC λ_ _=>((zC λ_ _=>o8).trans o8).trans (zC λ_ _=>o8)
 refine(sc4 _).trans<|zC λW9 _=>zC λq2 _=>
  (mY (W9.comp p1) (q1.comp q2) _ λp q h=>t6 λe=>
   h ⟨(qpath_eq_iff.mp e.1).symm,(qpath_eq_iff.mp e.2).symm⟩).trans
    (t7 ⟨rfl,rfl⟩)
lemma jl {W:Type 1}[y0 W][t4 K W]{W5 W6:V}(c:K) (w:W) (a:ei W5) (d:iY W6) (φ:toMod (aw (K:=
  K) W W5 W6)⟶oQ K V):
  aF ⟨W5,a.1,a.2⟩ ⟨d.1,W6,d.2⟩ (bG (φ.hom (cGen (c•w))))=
   c*aF ⟨W5,a.1,a.2⟩ ⟨d.1,W6,d.2⟩ (bG (φ.hom (cGen w))):=by
 refine(z5 (aF _ _) ((z5 (λz=>bG (φ.hom z)) ((cGen.map_smul c w).trans (bZ ..).symm)).trans (iE φ _ _))).trans ?_
 rw[<-Algebra.commutes,<-Algebra.smul_def,s7,smul_eq_mul]
lemma fY {W:Type 1}[y0 W][t4 K W]{W5 W6:V}(g:a8 (du (K:=
  K) W W5 W6)) (μ:W→ₗ[K]K) (a:ei W5) (b:iY W6):
  cg g (da μ a b)=μ (g.val a.1 b.1 a.2 b.2):=by
 refine(mY a b _ λx y h=>?_).trans ?_
 ·
  rw[fB]
  rw[s7,cl _ _ ⟨W5,a.1,a.2⟩ ⟨b.1,W6,b.2⟩,t6 λ⟨g1,g2⟩=>h ⟨by
    rcases x;rcases a;cases g1;rfl,
    by rcases y;rcases b;cases g2;rfl⟩,smul_zero]
 · rw[fB];rw[s7,cl _ _ ⟨W5,a.1,a.2⟩ ⟨b.1,W6,b.2⟩,t7 ⟨rfl,rfl⟩,smul_eq_mul,mul_one]
omit [Quiver.{1} V][Fintype V][DecidableEq V][zB V]
 [zG V] in
lemma jU{R:Type 1}[Ring R][Algebra K R]:(∀{X Y:ModuleCat.{1} R} (c:K) (α:zX X Y 0) (x),(Ext.homEquiv₀ (c•α)).hom x=algebraMap K R c•(Ext.homEquiv₀ α).hom x)/\ (∀{X Y:ModuleCat.{1} R} (c:K) (α:zX X Y 0) (φ ψ:Y⟶Y),(∀y,ψ.hom y=algebraMap K R c•φ.hom y)->α.comp (.mk₀ ψ) (t9 0)=c•α.comp (.mk₀ φ) (t9 0))/\ (∀{X Y:ModuleCat.{1} R} (c:K) (φ ψ:X⟶Y),(∀x,ψ.hom x=algebraMap K R c•φ.hom x)->Ext.mk₀ ψ=c•Ext.mk₀ φ)/\ True:=
 ⟨λc α x=>by
    have h:Ext.homEquiv₀ (c•α)=c•Ext.homEquiv₀ α:=
      Ext.homEquiv₀.symm.injective<|(Ext.homEquiv₀.symm_apply_apply _).trans<|(z5 (c • ·) (Ext.homEquiv₀.symm_apply_apply α)).symm.trans (Ext.mk₀_smul c _).symm
    exact z5 (·.hom x) h,
  λc α φ ψ h=>by
    have:ψ=c•φ:=ok<|nM h
    rw[this,Ext.mk₀_smul,Ext.comp_smul],
  λc φ ψ h=>by
    have:ψ=c•φ:=ok<|nM h
    rw[this,Ext.mk₀_smul],
  trivial⟩
omit [Field K][Quiver.{1} V][Fintype V][DecidableEq V][zB V]
 [zG V] in
lemma ext_mk0_sum.{u}{R:Type 1}[Ring R]{X Y:ModuleCat.{1} R}{ι:Type u}[zI ι](k:ι->(X⟶Y)):Ext.mk₀ (∑j,k j)=∑j,Ext.mk₀ (k j):=Ext.mk₀_sum k
lemma rawPair_lin {W:Type 1}[y0 W][t4 K W]{W5 W6:V}:
  (∀(g:a8 (du (K:=K) W W5 W6)) (φ ψ:toMod (aw (K:=K) W W5 W6)⟶oQ K V),cg g (φ+ψ)=cg g φ+cg g ψ)/\
  (∀(g:a8 (du (K:=K) W W5 W6)) (c:K) (φ ψ:toMod (aw (K:=K) W W5 W6)⟶oQ K V),
   (∀x,ψ.hom x=algebraMap K (w3 K V)ᵐᵒᵖ c•φ.hom x)->
   cg g ψ=c*cg g φ)/\
  (∀(g1 g2:a8 (du (K:=K) W W5 W6)) (φ:toMod (aw (K:=K) W W5 W6)⟶oQ K V),cg (g1+g2) φ=cg g1 φ+cg g2 φ)/\
  (∀(c:K)(g:a8 (du (K:=K) W W5 W6)) (φ:toMod (aw (K:=K) W W5 W6)⟶oQ K V),
   cg (c•g) φ=c*cg g φ):=by
 have h2 {α β:Type 1}[zI α][zI β] (f1 e:α->β->K):
   (∑a,∑b,(f1 a b+e a b))=(∑a,∑b,f1 a b)+∑a,∑b,e a b:=by
  simp_rw [Finset.sum_add_distrib]
 have hm {α β:Type 1}[zI α][zI β] (c:K) (f:α->β->K):
   (∑a,∑b,c*f a b)=c*∑a,∑b,f a b:=by simp_rw [<-Finset.mul_sum]
 exact⟨λg φ ψ=>(zC λa _=>zC λd _=>
   (z5 (aF _ _) ((rfl:bG ((φ+ψ).hom _)=_))).trans (s5 _ _ _)).trans (h2 _ _),
  λg c φ ψ h=>(zC λa _=>zC λd _=>(z5 (aF _ _) ((z5 bG (h _)).trans (kF c _))).trans ((s7 ..).trans (pb ..))).trans (hm c _),
  λg1 g2 φ=>(zC λa _=>zC λd _=>(z5 (λz=>aF _ _ (bG (φ.hom z))) (cGen.map_add (g1.val a.1 d.1 a.2 d.2) (g2.val a.1 d.1 a.2 d.2))).trans ((z5 (aF _ _) ((φ.hom.map_add ..))).trans (s5 _ _ _))).trans (h2 _ _),
  λc g φ=>(zC λa _=>zC λd _=>jl c (g.val a.1 d.1 a.2 d.2) a d φ).trans (hm c _)⟩
omit [Field K][Quiver.{1} V][Fintype V][DecidableEq V][zB V]
 [zG V] in
lemma ext_add0{R:Type 1}[Ring R]:(∀{X Y:ModuleCat.{1} R} (α β:zX X Y 0),Ext.homEquiv₀ (α+β)=Ext.homEquiv₀ α+Ext.homEquiv₀ β)/\ (∀{X Y Z:ModuleCat.{1} R} (f:X⟶Y) (g:Y⟶Z),(Ext.mk₀ f).comp (.mk₀ g) (t9 0)= .mk₀ (f≫g)):=⟨λα β=>Ext.addEquiv₀.map_add α β,λf g=>Ext.mk₀_comp_mk₀ f g⟩
lemma ma (W:Type 1) [y0 W][t4 K W] (W5 W6:V):
  ∃F:a8 (du (K:=K) W W5 W6) →+ ExtDualSpace K V (toMod (aw (K:=K) W W5 W6)) 0,
   (∀(c:K) g α,(F (c•g)).1 α=c*(F g).1 α)/\
   ∀g (φ:toMod (aw (K:=K) W W5 W6)⟶oQ K V),
    (F g).1 (.mk₀ φ)=cg g φ:=by
 let C:=toMod (aw (K:=K) W W5 W6);let Y:=oQ K V
 let h0:=Ext.homEquiv₀ (X:=C) (Y:=Y)
 have h0a (α β):h0 (α+β)=h0 α+h0 β:=ext_add0.1 α β
 exact⟨mk' (λg=>⟨⟨⟨λα=>cg g (h0 α),λα β=>
   (z5 (cg g) (h0a α β)).trans (rawPair_lin.1 g _ _)⟩,
   λc α=>rawPair_lin.2.1 g c (h0 α) (h0 (c•α)) ((jU (K:=K)).1 c α)⟩⟩)
   λg1 g2=>z5 pe<|nM λα=>rawPair_lin.2.2.1 g1 g2 (h0 α),
  λc g α=>rawPair_lin.2.2.2 c g (h0 α),
  λg φ=>z5 (cg g) (h0.apply_symm_apply φ)⟩
lemma g5 (W:Type 1) [y0 W][t4 K W] (W5 W6:V):
  ∃G:toMod (du (K:=K) W W5 W6)⟶oS K V (toMod (aw (K:=K) W W5 W6)) 0,
   ∀g (φ:toMod (aw (K:=K) W W5 W6)⟶oQ K V),
    (G.hom g).1 (.mk₀ φ)=cg g φ:=by
 obtain⟨F,e,hF⟩:=ma (K:=K) W W5 W6
 let C:=toMod (aw (K:=K) W W5 W6);let h0:=Ext.homEquiv₀ (X:=C) (Y:=oQ K V)
 let M0:t4 K (ExtDualSpace K V C 0):=
  {smul:=λc x=>⟨c•x.1⟩,one_smul:=λ_=>z5 pe (one_smul ..),
   mul_smul:=λ_ _ _=>z5 pe (mul_smul ..),
   smul_zero:=λ_=>z5 pe (smul_zero _),
   smul_add:=λ_ _ _=>z5 pe (smul_add ..),
   add_smul:=λ_ _ _=>z5 pe (add_smul ..),
   zero_smul:=λ_=>z5 pe (zero_smul ..)}
 let Fl:@LinearMap K K _ _ (.id K) (a8 (du (K:=K) W W5 W6)) (ExtDualSpace K V C 0) _ _ _ M0:=
  @LinearMap.mk K K _ _ (.id K) _ _ _ _ _ M0 F.toAddHom λc g=>z5 pe<|nM (e c g)
 refine⟨ModuleCat.ofHom ⟨F.toAddHom,@gg K V _ _ _ _ _ _ _ _ _ _ M0 _ dP
  (λc z x=>z5 pe<|nM λα=>
   (z5 x.1 ((jU (K:=K)).2.1 c α (envLeftMulEnd K V z) (envLeftMulEnd K V (c•z))
    λy=>(p9 c z (bG y)).trans (kF c _).symm)).trans
     ((x.1.map_smul ..).trans (pb ..))) Fl
  λp1 j g=>z5 pe<|nM λα=>by
   rw[<-h0.symm_apply_apply α]
   exact(hF _ (h0 α)).trans ((lQ p1 j g (h0 α)).trans ((z5 (F g).1 (ext_add0.2 (h0 α) _)).trans (hF g _)).symm)⟩,hF⟩
def m9 (W:Type 1) [y0 W][t4 K W]
  [zF K W] (W5 W6:V):
  toMod (du (K:=K) W W5 W6)≅oS K V (toMod (aw (K:=K) W W5 W6)) 0:=by
 let C:=toMod (aw (K:=K) W W5 W6);let Y:=oQ K V
 let h0:=Ext.homEquiv₀ (X:=C) (Y:=Y);let b:=Module.finBasis K W
 let G:=(g5 (K:=K) W W5 W6).choose
 have hF:=(g5 (K:=K) W W5 W6).choose_spec
 have:IsIso G:=(ConcreteCategory.isIso_iff_bijective G).mpr
  ⟨λg1 g2 h=>z5 a8.mk<|z3 λr s p=>
    z1 λq=>b.ext_elem λi=>(fY g1 (b.coord i) ⟨r,p⟩ ⟨s,q⟩).symm.trans<|(hF g1 _).symm.trans<|(z7 (z5 ExtDualSpace.func h) _).trans<|(hF g2 _).trans (fY g2 _ _ _),
   fun Λ=>⟨⟨λr s p q=>∑i,Λ.1 (.mk₀ (da (b.coord i) ⟨r,p⟩ ⟨s,q⟩))•b i⟩,
    z5 pe<|nM λα=>by
     rw[<-h0.symm_apply_apply α];let φ:=h0 α;refine(hF _ φ).trans (Eq.trans ?_ (z5 (λψ=>Λ.1 (.mk₀ ψ)) (ks b φ)).symm)
     have mks1 {ι':Type 1}[zI ι'] (k:ι'->(C⟶Y)): Λ.1 (.mk₀ (∑j,k j))=∑j,Λ.1 (.mk₀ (k j)):=
      (z5 Λ.1 (ext_mk0_sum k)).trans (s6 Λ.1 (λj=> .mk₀ (k j)) univ)
     have mks0 {ι':Type}[zI ι'] (k:ι'->(C⟶Y)): Λ.1 (.mk₀ (∑j,k j))=∑j,Λ.1 (.mk₀ (k j)):=
      (z5 Λ.1 (ext_mk0_sum k)).trans (s6 Λ.1 (λj=> .mk₀ (k j)) univ)
     let gm (a:ei W5) (d:iY W6) (i):=
      da (aF ⟨W5,a.1,a.2⟩ ⟨d.1,W6,d.2⟩ (bG (φ.hom (cGen (b i))))•b.coord i) a d
     refine Eq.trans (zC λa _=>Eq.trans ?_ (mks1 (λd=>∑i,gm a d i)).symm) (mks1 (λa=>∑d,∑i,gm a d i)).symm
     refine zC λd _=>Eq.trans ?_ (mks0 (gm a d)).symm
     let cf (i):=Λ.1 (.mk₀ (da (b.coord i) a d))•b i
     refine((z5 (λz=>aF _ _ (bG (φ.hom z))) (s6 cGen cf univ)).trans
      ((z5 (aF _ _) (mod_sum_hom.1 φ (λi=>cGen (cf i)))).trans (s6 (aF _ _) (λi=>bG (φ.hom (cGen (cf i)))) univ))).trans
       (zC λi _=>?_)
     let k:=aF ⟨W5,a.1,a.2⟩ ⟨d.1,W6,d.2⟩ (bG (φ.hom (cGen (b i))))
     exact(jl _ (b i) a d φ).trans ((mul_comm _ _).trans ((z5 Λ.1 ((jU (K:=K)).2.2.1 k (da (b.coord i) a d) _ (kM k (b.coord i) a d))).trans ((Λ.1.map_smul ..).trans (pb ..))).symm)⟩⟩
 exact asIso G
omit [DecidableEq V][zB V]
 [zG V] in
def gF {ι:Type 1}[zI ι][zE ι] (U T:ι->V)
  (W:ι->Type 1) [∀i,y0 (W i)][∀i,t4 K (W i)]
  [∀i,zF K (W i)]:
  toMod (gG λi=>du (K:=K) (W i) (U i) (T i))≅
   oS K V (toMod (gG λi=>aw (K:=K) (W i) (U i) (T i))) 0:=by
 let e (i):=m9 (K:=K) (W i) (U i) (T i)
 let pr {A B:ModuleCat.{1} (w3 K V)ᵐᵒᵖ} (f:A⟶B):=mK (K:=K) f
 have a0 {F:ι->QB K V}:∑i,ai (ct F i)≫ai (aS F i)= 𝟙 _:=
  ok<|nM λx=>by
   rw[ModuleCat.hom_sum,LinearMap.sum_apply]
   exact z5 a8.mk<|z3 λu v j=>
    (z9 (hO (X:=gG F) (univ:Finset ι) _ u v) j).trans<|
     (r9 j univ _).trans<|(aE j _ λi h=>
      os (M:=λk=>(F k).S u v) h (x.val u v i)).trans
       (r5 (M:=λk=>(F k).S u v) j (x.val u v j))
 have c {F:ι->QB K V} (i j):ai (aS F i)≫ai (ct F j)=
   if h:i=j then eqToHom (h▸rfl) else 0:=
  ok<|nM λx=>z5 a8.mk<|z2 λu v=>by
   by_cases h:i=j
   · subst h;simp only[↓reduceDIte,eqToHom_refl];exact r5 (M:=λk=>(F k).S u v) i (x.val u v)
   · simp only[s9 h];exact os (M:=λk=>(F k).S u v) h (x.val u v)
 have w {A B C} (f:A⟶B) (g:B⟶C):pr f≫pr g=pr (f≫g):=
  ok<|nM fun Λ=>z5 pe<|nM λα=>z5 Λ.1<|(Ext.comp_assoc _ _ α (t8 0) (t8 0) (t8 0)).symm.trans (z5 (·.comp α (t8 0)) (Ext.mk₀_comp_mk₀ f g))
 have p0 {A B}:pr (0:A⟶B)=0:=ok<|nM fun Λ=>
  z5 pe<|nM λα=>by change Λ.1 ((Ext.mk₀ 0).comp α (t8 0))=0;rw[Ext.mk₀_zero,Ext.zero_comp,t5]
 have p1 {A}:pr (𝟙 A)= 𝟙 _:=ok<|nM λ_=>
  z5 pe<|nM λ_=>z5 _ (Ext.mk₀_id_comp _)
 let Fd (k):=du (K:=K) (W k) (U k) (T k);let Fc (k):=aw (K:=K) (W k) (U k) (T k)
 refine⟨∑i,ai (ct Fd i)≫(e i).hom≫pr (ai (aS Fc i)),∑i,pr (ai (ct Fc i))≫(e i).inv≫ai (aS Fd i),?_,?_⟩
 ·
  simp only[Preadditive.sum_comp,Preadditive.comp_sum,Category.assoc]
  exact(zC λi _=>(aE i _ λj h=>by
   rw[<-Category.assoc (pr _),w,c j i,s9 h,p0];simp only[Limits.zero_comp,Limits.comp_zero]).trans<|by
   rw[<-Category.assoc (pr _),w,c i i,s8 rfl,eqToHom_refl,p1,Category.id_comp,<-Category.assoc (e i).hom,Iso.hom_inv_id,Category.id_comp]).trans a0
 ·
  simp only[Preadditive.sum_comp,Preadditive.comp_sum,Category.assoc]
  refine(zC λi _=>(aE i _ λj h=>by
   rw[<-Category.assoc (ai (aS Fd j)),c j i,s9 h];simp only[Limits.zero_comp,Limits.comp_zero]).trans<|by
   rw[<-Category.assoc (ai (aS Fd i)),c i i,s8 rfl,eqToHom_refl,Category.id_comp,<-Category.assoc (e i).inv,Iso.inv_hom_id,Category.id_comp,w]).trans<|ok<|nM fun Λ=>
   z5 pe<|nM λα=>?_
  let evα:=mk' (λd:ExtDualSpace K V (toMod (gG Fc)) 0=>d.1 α) λ_ _=>rfl
  refine((z5 evα (mod_sum_hom.2 _ Λ)).trans (s6 evα _ univ)).trans ?_
  change (∑i,Λ.1 ((Ext.mk₀ _).comp α (t8 0)))=_
  rw[<-s6,<-Ext.sum_comp,<-Ext.mk₀_sum,a0,Ext.mk₀_id_comp]
omit [Field K][Quiver.{1} V][Fintype V][DecidableEq V]
 [zB V][zG V] in
lemma eh {V':Type}[Quiver.{1} V'][zI V'][zE V']
  [∀u v:V',zI (u⟶v)][∀x y:V',zI (zR x y)]
  [∀x y:V',zE (zR x y)] (M:V'->Type 1) [∀w,y0 (M w)]
  (act:∀{W7 W8:V'},(W7⟶W8)->M W8 →+ M W7) (u:V'):
  let actP {a b:V'} (p:zR a b):M b →+ M a:=
   @Path.rec V' _ a (λ{b} _=>M b →+ M a) (.id _) (λ_ e ih=>ih.comp (act e)) b p
  let d (g:∀a:oX V',zR u a.1->M a.2.1) (W5:V') (p:zR u W5):=
   (∑W7,∑e:W7⟶W5,∑p1,if p1.cons e=p then g ⟨W7,W5,e⟩ p1 else 0) -
     ∑W8,∑e:W5⟶W8,act e (g ⟨W5,W8,e⟩ p)
  let h (f:∀W5,zR u W5->M W5) (a:oX V') (p1:zR u a.1):=
   ∑w,∑q:zR a.2.1 w,actP q (f w ((p1.cons a.2.2).comp q))
  let ε (f:∀W5,zR u W5->M W5):M u:=∑W5,∑p,actP p (f W5 p)
  let i (m:M u) (W5:V') (p:zR u W5):M W5:=
   if hk:u=W5 then if p=hk▸.nil then hk▸m else 0 else 0
  (∀g,h (d g)=g)/\(∀f,d (h f)+i (ε f)=f)/\(∀m,ε (i m)=m):=by
 classical intro actP d h ε i
 have hc {W5 W7:V'} (e:W7⟶W5) (p1:zR u W7)
   (g:∀a:oX V',zR u a.1->M a.2.1):
   (∑j,∑e':j⟶W5,∑a0,if a0.cons e'=p1.cons e then g ⟨j,W5,e'⟩ a0 else 0)=
     g ⟨W7,W5,e⟩ p1:=
  (aE W7 _ λ_ k=>z8 λ_ _=>z8 λ_ _=>
   t6 λr=>by cases r;exact k rfl).trans<|(aE e _ λ_ k=>
   z8 λ_ _=>t6 λr=>by cases r;exact k rfl).trans<|
   (aE p1 _ λ_ k=>t6 λr=>by cases r;exact k rfl).trans (t7 rfl)
 refine⟨λg=>z1 λ⟨W7,W8,e⟩=>z1 λp1=>?_,
  λf=>z2 λW5 p=>?_,
  λm=>(aE u _ λ_ k=>by simp[i,k.symm]).trans
   ((aE .nil _ λ_ k=>by simp[i,k]).trans (by simp[i];rfl))⟩
 ·
  simp only[h,d,r4,s6,q7]
  let F:(Σ w,zR W8 w)->M W8
   | ⟨_,.nil⟩=>g ⟨W7,W8,e⟩ p1
   | ⟨u3,.cons q f⟩=>actP (q.cons f) (g ⟨_,u3,f⟩ ((p1.cons e).comp q))
  have hq (w) (q:zR W8 w):actP q (∑x,∑f:x⟶w,∑r,
     if r.cons f=(p1.cons e).comp q then g ⟨x,w,f⟩ r else 0)=F ⟨w,q⟩:=by
   cases q with | nil=>exact hc e p1 g | cons q f=>exact z5 (actP (q.cons f)) (hc f ((p1.cons e).comp q) g)
  simp_rw [<-map_sum,hq]
  let eB:Unit⊕(Σ w,zR W8 w×Σ u3,w⟶u3)≃Σ w,zR W8 w:=
   ⟨fun | .inl ()=>⟨W8,.nil⟩ | .inr ⟨_,q,u3,f⟩=>⟨u3,q.cons f⟩,
    fun | ⟨_,.nil⟩=> .inl () | ⟨u3,.cons q f⟩=> .inr ⟨_,q,u3,f⟩,
    by rintro(⟨⟩ | ⟨_,_,_,_⟩) <;> rfl,λ⟨_,q⟩=>by cases q <;> rfl⟩
  rw[<-p4 (f:=F),<-o3 eB,o5,Fintype.sum_unique]
  simp only[eB,Equiv.coe_fn_mk,Fintype.sum_sigma,Fintype.sum_prod_type,F,s6]
  exact ov ..
 ·
  have hP {a b c:V'} (r:zR a b) (q:zR b c) (m):
     actP (r.comp q) m=actP r (actP q m):=by induction q with | nil=>rfl | cons _ _ ih=>exact ih _
  have ht:(∑W8,∑e:W5⟶W8,act e (h f ⟨W5,W8,e⟩ p))=
     (∑w,∑q:zR W5 w,actP q (f w (p.comp q)))-f W5 p:=eq_sub_of_add_eq'<|by
   conv_rhs=>rw[kD W5 λw q=>actP q (f w (p.comp q))]
   exact z5 (_ + ·) (zC λ_ _=>zC λe _=>by
     simp only[h,s6];exact zC λ_ _=>zC λq _=>by
      rw[(by rw[<-Path.comp_assoc];rfl:(p.cons e).comp q=p.comp (e.toPath.comp q)),hP];rfl)
  change d (h f) W5 p+i (ε f) W5 p=f W5 p;dsimp only[d];rw[ht]
  cases p with
  | nil=>
       have hn {x} (e':x⟶u) (p':zR u x):p'.cons e'≠.nil:=nofun
       simp only[i,ε,↓reduceDIte,↓reduceIte,q9,t6 (hn _ _),Finset.sum_const_zero];abel
  | cons p1 e=>
   have:i (ε f) _ (p1.cons e)=0:=by by_cases k:u=W5 <;> [subst k;exact s9 k];simp[i]
   rw[hc,this,add_zero];dsimp[h];abel
lemma gR [zA V] (N:V->Type 1) [∀w,y0 (N w)]
  (act:∀{j c:V},(j⟶c)->N j →+ N c) (v:V):
  let actP {a b:V} (q:zR a b):N a →+ N b:=
   @Path.rec V _ a (λ{b} _=>N a →+ N b) (.id _) (λ_ e ih=>(act e).comp ih) b q
  let d (g:∀b:oX V,zR b.2.1 v->N b.1) (W6:V) (q:zR W6 v):=
   (∑c,∑e:W6⟶c,∑q1,if e.toPath.comp q1=q then g ⟨W6,c,e⟩ q1 else 0) -
    ∑j,∑e:j⟶W6,act e (g ⟨j,W6,e⟩ q)
  let h (f:∀W6,zR W6 v->N W6) (b:oX V) (q1:zR b.2.1 v):=
   ∑w,∑q:zR w b.1,actP q (f w (q.comp (b.2.2.toPath.comp q1)))
  let ε (f:∀W6,zR W6 v->N W6):N v:=∑W6,∑q,actP q (f W6 q)
  let i (n:N v) (W6:V) (q:zR W6 v):N W6:=
   if hk:v=W6 then if q=hk▸.nil then hk▸n else 0 else 0
  (∀g,h (d g)=g)/\(∀f,d (h f)+i (ε f)=f)/\(∀n,ε (i n)=n)/\
   (∀g,ε (d g)=0):=by
 classical intro actP d h ε i
 let _ (x y:OppV V):zE (zR x y):=Equiv.decidableEq (aI x y).symm
 obtain⟨s1,s2,s3⟩:=eh (V':=OppV V) (λa=>N a.1) act ⟨v⟩
 have hP {a b:OppV V} (q:zR a b) (n:N b.1):
   @Path.rec (OppV V) _ a (λ{b} _=>N b.1 →+ N a.1) (.id _)
    (λ_ e ih=>ih.comp (act e)) b q n=actP (a7 q) n:=by
  have pc {x y z:V} (f:x⟶y) (r:zR y z) (m):
    actP r (act f m)=actP (f.toPath.comp r) m:=by
   induction r with | nil=>rfl | cons _ g ih=>exact z5 (act g) ih
  induction q with
  | nil=>simp only[a7];rfl
  | cons _ e ih=>simp only[a7];exact(ih _).trans (pc e _ n)
 have hd (g) (a:OppV V) (q):d g a.1 (a7 q)=
   (∑a₁,∑e:a₁⟶a,∑q1:zR ⟨v⟩ a₁,
    if q1.cons e=q then g ⟨a.1,a₁.1,e⟩ (a7 q1) else 0) -
   ∑a₂,∑e:a⟶a₂,act e (g ⟨a₂.1,a.1,e⟩ (a7 q)):=
  z6 _ (x6 (dy V) _ _ λx=>zC
   λ(e:(⟨x⟩:OppV V)⟶a) _=>x6 (aI ⟨v⟩ ⟨x⟩) _ _ λp=>by
    have hu:a7 ((al p).cons e)=(Quiver.Hom.toPath (V:=V) e).comp p:=by simp[a7,ae]
    exact if_congr ⟨λk=>(aI ⟨v⟩ a).symm.injective (hu.trans k),λk=>hu.symm.trans (z5 a7 k)⟩ (z5 (g ⟨a.1,x,e⟩) (ae p).symm) rfl)
   (x6 (dy V) _ _ λ_=>rfl)
 have hh (f) (b:oX (OppV V)) (q1):h f ⟨b.2.1.1,b.1.1,b.2.2⟩ (a7 q1)=
   ∑w:OppV V,∑q:zR b.2.1 w,actP (a7 q) (f w.1 (a7 ((q1.cons b.2.2).comp q))):=
  x6 (dy V) _ _ λx=>x6 (aI b.2.1 ⟨x⟩) _ _
   λp=>by dsimp only[dy,aI,Equiv.coe_fn_mk];simp only[dk,a7,ae];rfl
 have hε (f):ε f=∑w:OppV V,∑q:zR ⟨v⟩ w,actP (a7 q) (f w.1 (a7 q)):=
  x6 (dy V) _ _ λx=>x6 (aI ⟨v⟩ ⟨x⟩) _ _
   λp=>by dsimp only[dy,aI,Equiv.coe_fn_mk];rw[ae];rfl
 have hi (n) (a:OppV V) (q):i n a.1 (a7 q)=
   if k:(⟨v⟩:OppV V)=a then if q=k▸.nil then (k▸n:N a.1) else 0 else 0:=by
  rcases a with ⟨W6⟩;by_cases hv:v=W6
  ·
   subst hv
   have h0:a7 q= .nil↔q= .nil:=
    ⟨λk=>(aI ⟨v⟩ ⟨v⟩).symm.injective (k.trans (by simp[aI,a7])),(·▸by simp[a7])⟩
   simp[i,h0]
  · rw[s9 (hv ∘ z5 OppV.val)];exact s9 hv
 have r1 (g):h (d g)=g:=z1 λ⟨j,c,e⟩=>z1 λq1=>by
  rw[<-ae q1];refine(hh (d g) ⟨⟨c⟩,⟨j⟩,e⟩ (al q1)).trans ?_
  simpa only[hP,<-hd,ae] using
   z9 (z9 (s1 λb q=>g ⟨b.2.1.1,b.1.1,b.2.2⟩ (a7 q)) ⟨⟨c⟩,⟨j⟩,e⟩) (al q1)
 have r2 (f):d (h f)+i (ε f)=f:=z2 λW6 q=>by have t:=z9 (z9 (s2 λa q=>f a.1 (a7 q)) ⟨W6⟩) (al q);simp only[hP] at t;change d (h f) W6 q+i (ε f) W6 q=f W6 q;have hh' (a₁ a₂:OppV V) (e:a₁⟶a₂) (q1):=hh f ⟨a₁,a₂,e⟩ q1;rw[<-ae q,hd,hi,hε];simp only[<-hh'] at t;exact t
 exact⟨r1,r2,λn=>by
  simpa only[hP,<-hi,<-hε] using s3 n,
  λg=>by simpa[r1 g,i] using z9 (z9 (r2 (d g)) v) .nil⟩
end
end QB
namespace QB
section
open CategoryTheory
variable {K V:Type}[Field K][Quiver.{1} V][Fintype V][DecidableEq V] [zB V][zG V]
def gK {ι:Type 1}[zE ι] (U T:ι->V)
  (W:ι->Type 1) [∀i,y0 (W i)][∀i,t4 K (W i)]
  {ua ta:V}{Wa:Type 1}[y0 Wa][t4 K Wa] (j:ι)
  (pL:zR ua (U j)) (qR:zR (T j) ta) (f:Wa→ₗ[K]W j):
  toMod (aw (K:=K) Wa ua ta)⟶toMod (gG λi=>aw (K:=K) (W i) (U i) (T i)):=
 let FC (i:ι):=aw (K:=K) (W i) (U i) (T i)
 let sG (w:W j):toMod (gG FC):=(ai (aS FC j)).hom (cGen w)
 fm (E:=toMod (gG FC))
  (mk' (λw=>op (bh (K:=K) pL qR)•sG (f w)) λa b=>by
   dsimp only[sG];rw[f.map_add,cGen.map_add]
   exact(z5 (op (bh (K:=K) pL qR) • ·)
    (s5 (ai (aS FC j)).hom _ _)).trans
     (@smul_add _ (toMod (gG FC)) _ _ (op (bh (K:=K) pL qR)) _ _))
  (λc w=>by
   change op (bh (K:=K) pL qR)•sG (f (c•w))=_
   dsimp only[sG];rw[f.map_smul,cGen.map_smul,<-bZ]
   refine(z5 (op (bh (K:=K) pL qR) • ·) (s7 (ai (aS FC j)).hom _ _)).trans ?_
   exact(mul_smul (op (bh (K:=K) pL qR))
     (op (algebraMap K _ c)) (sG (f w))).symm.trans
    ((z5 (λz=>op z•sG (f w)) (p7 c _)).trans (mul_smul (op (algebraMap K _ c)) (op (bh pL qR)) (sG (f w)))))
  λw=>by change op (bh (K:=K) (.nil:zR ua ua) (.nil:zR ta ta))•(op (bh (K:=K) pL qR)•sG (f w))=_;rw[<-mul_smul,<-MulOpposite.op_mul,f4,s8 ⟨rfl,rfl⟩,q9,Path.comp_nil];rfl
lemma kL {ι:Type 1}[zE ι]{U T:ι->V}
  {W:ι->Type 1}[∀i,y0 (W i)][∀i,t4 K (W i)]
  {e ta:V}{Wa:Type 1}[y0 Wa][t4 K Wa] (j c:ι)
  (pL:zR e (U j)) (qR:zR (T j) ta) (f:Wa→ₗ[K]W j)
  (x:a8 (aw Wa e ta)) (u v p q):
  ((gK U T W j pL qR f).hom x).val u v c p q=if h:j=c then
   ∑p1:zR u e,∑q1:zR ta v,
    if p1.comp pL=h.symm▸p/\qR.comp q1=h.symm▸q then h▸f (x.val u v p1 q1) else 0
  else 0:=by
 let FC (i:ι):=aw (K:=K) (W i) (U i) (T i)
 let sG (w:W j):a8 (gG FC):=(ai (aS FC j)).hom (cGen w)
 let ev:=mk' (λz:a8 (gG FC)=>z.val u v c p q) λ_ _=>rfl
 have a0 (a:iY e) (b:ei ta):
   ev (op (bh (K:=K) a.2 b.2)•(op (bh (K:=K) pL qR)•sG (f (x.val a.1 b.1 a.2 b.2))))=
   if h:j=c then
    if (⟨u,h.symm▸p⟩:iY (U j))=⟨a.1,a.2.comp pL⟩/\
      (⟨v,h.symm▸q⟩:ei (T j))=⟨b.1,qR.comp b.2⟩ then h▸f (x.val a.1 b.1 a.2 b.2) else 0
   else 0:=by
  have he:op (bh (K:=K) a.2 b.2)•
    (op (bh (K:=K) pL qR)•sG (f (x.val a.1 b.1 a.2 b.2)))=
    (ai (aS FC j)).hom (op (bh (K:=K) (a.2.comp pL) (qR.comp b.2))•cGen (f (x.val a.1 b.1 a.2 b.2))):=
   (mul_smul (op (bh (K:=K) a.2 b.2)) (op (bh (K:=K) pL qR)) _).symm.trans
    ((z5 (λz=>op z•sG (f (x.val a.1 b.1 a.2 b.2)))
     ((f4 pL qR a.2 b.2).trans (s8 ⟨rfl,rfl⟩))).trans
      (s7 (ai (aS FC j)).hom _ _).symm)
  refine(z5 (λz:a8 (gG FC)=>z.val u v c p q) he).trans ?_
  by_cases h:j=c
  · subst h;rw[s8 rfl];exact(z9 (z9 (r5 (M:=λk=>(FC k).S u v) j _) p) q).trans (jL (K:=K) ⟨a.1,a.2.comp pL⟩ ⟨b.1,qR.comp b.2⟩ (f (x.val a.1 b.1 a.2 b.2)) u v p q)
  · rw[s9 h];exact z9 (z9 (os (M:=λk=>(FC k).S u v) h _) p) q
 refine((s6 ev _ .univ).trans<|zC λa _=>(s6 ev _ .univ).trans<|zC λb _=>a0 a b).trans ?_
 by_cases h:j=c <;> [subst h;simp[h]]
 simp only[↓reduceDIte,Fintype.sum_sigma]
 rw[aE u _ λ_ k=>z8 λ_ _=>z8 λ_ _=>z8 λ_ _=>t6 (k ∘ Eq.symm ∘ z5 Sigma.fst ∘ And.left)]
 exact zC λ_ _=>(aE v _ λ_ k=>z8 λ_ _=>
  t6 (k ∘ Eq.symm ∘ z5 Sigma.fst ∘ And.right)).trans
   (zC λ_ _=>by simp[eq_comm])
def dG (X:QB K V):
   Hom (gG λi:ULift.{1} (V×V)=>aw (K:=K) (X.S i.1.1 i.1.2) i.1.1 i.1.2) X:=
 let FC (i:ULift.{1} (V×V)):=aw (K:=K) (X.S i.1.1 i.1.2) i.1.1 i.1.2
 ⟨λu v=>⟨⟨λf=>∑W5,∑p,∑W6,∑q,X.l p v (X.rP q W5 (f ⟨W5,W6⟩ p q)),
     λa b=>by
       refine(zC λW5 _=>(zC λp _=>
         (zC λW6 _=>(zC λq _=>?_).trans o1).trans o1).trans
         o1).trans o1
       exact(z5 (X.l p v) ((X.rP q W5).map_add (a ⟨W5,W6⟩ p q) (b ⟨W5,W6⟩ p q))).trans ((X.l p v).map_add ..)⟩,
   λc a=>by
     refine(zC λW5 _=>(zC λp _=>
       (zC λW6 _=>(zC λq _=>?_).trans Finset.smul_sum.symm).trans Finset.smul_sum.symm).trans
       Finset.smul_sum.symm).trans Finset.smul_sum.symm
     exact(z5 (X.l p v) ((X.rP q W5).map_smul c (a ⟨W5,W6⟩ p q))).trans ((X.l p v).map_smul c _)⟩,
  λ{W7 W8} e v f=>by
    change _=X.L e v (∑W5,_);simp only[s6];refine zC λW5 _=>?_
    have hs (p:zR W7 W5) (W6) (q:zR W6 v):
        X.l p v (X.rP q W5 (∑r:zR W8 W5,
          if e.toPath.comp r=p then f ⟨W5,W6⟩ r q else 0))=
        ∑r,if e.toPath.comp r=p then X.l p v (X.rP q W5 (f ⟨W5,W6⟩ r q)) else 0:=by
      rw[s6,s6];exact zC λ_ _=>by split_ifs <;> simp
    change (∑p,∑W6,∑q,X.l p v (X.rP q W5 (∑r,_)))=_
    simp_rw [hs];rw[Finset.sum_comm];conv_rhs=>rw[Finset.sum_comm]
    refine zC λW6 _=>?_
    rw[Finset.sum_comm];conv_rhs=>rw[Finset.sum_comm]
    refine zC λq _=>Finset.sum_comm.trans<|zC λr _=>(aE (e.toPath.comp r) _ λ_ h=>t6 h.symm).trans ?_
    rw[t7 rfl,X.lactPath_comp e.toPath r v];simp only[l,Quiver.Hom.toPath];rfl,
  λ{v1 v2} e u f=>by
    change _=X.R e u (∑W5,_);simp only[s6];refine zC λW5 _=>zC λp _=>zC λW6 _=>?_
    have hs (q:zR W6 v2):
        X.l p v2 (X.rP q W5 (∑r:zR W6 v1,
          if r.cons e=q then f ⟨W5,W6⟩ p r else 0))=
        ∑r,if r.cons e=q then X.l p v2 (X.rP q W5 (f ⟨W5,W6⟩ p r)) else 0:=by
      rw[s6,s6];exact zC λ_ _=>by split_ifs <;> simp
    change (∑q,X.l p v2 (X.rP q W5 (∑r,_)))=_
    simp_rw [hs];refine Finset.sum_comm.trans<|zC λr _=>
      (aE (r.cons e) _ λ_ h=>t6 h.symm).trans ?_
    rw[t7 rfl]
    exact(z5 (X.l p v2) (by simp only[rP];rfl)).trans
      (by
        simpa only[rP,Quiver.Hom.toPath,x9,LinearMap.id_apply]
        using X.lactPath_ractPath p e.toPath (X.rP r W5 (f ⟨W5,W6⟩ p r)))⟩
abbrev f5[zA V]{N:V->Type 1}[∀w,AddCommGroup (N w)](act:∀{W7 W8},(W7⟶W8)->N W8 →+ N W7){u:V}(g:∀a:oX V,zR u a.1->N a.2.1)(W5:V)(p:zR u W5):N W5:=
 (∑W7,∑e:W7⟶W5,∑p1,if p1.cons e=p then g ⟨W7,W5,e⟩ p1 else 0) -
  ∑W8,∑e:W5⟶W8,act e (g ⟨W5,W8,e⟩ p)
abbrev eF[zA V](X:QB K V)(W5:V){v:V}(g:∀b:oX V,zR b.2.1 v->X.S W5 b.1)(W6:V)(q:zR W6 v):X.S W5 W6:=
 (∑c,∑e:W6⟶c,∑k,if e.toPath.comp k=q then g ⟨W6,c,e⟩ k else 0) -
  ∑j,∑e:j⟶W6,X.R e W5 (g ⟨j,W6,e⟩ q)
abbrev bQ (V:Type) [Quiver.{1} V]:=(oX V×ULift.{1} V)⊕(ULift.{1} V×oX V)
abbrev bI(i:bQ V):V:=Sum.casesOn i (λa=>a.1.1) λb=>b.1.1
abbrev bJ(i:bQ V):V:=Sum.casesOn i (λa=>a.2.1) λb=>b.2.2.1
abbrev i4(i:bQ V):V:=Sum.casesOn i (λa=>a.1.2.1) λb=>b.1.1
abbrev hV(i:bQ V):V:=Sum.casesOn i (λa=>a.2.1) λb=>b.2.1
abbrev lN[zA V](X:QB K V){u v:V}(y:∀i:bQ V,zR u (bI i)->zR (bJ i) v->X.S (i4 i) (hV i))(j:ULift.{1} (V×V))(p:zR u j.1.1)(q:zR j.1.2 v):X.S j.1.1 j.1.2:=f5 (λe=>(X.L e j.1.2).toAddMonoidHom) (λa p=>y (.inl (a,⟨j.1.2⟩)) p q) j.1.1 p +eF X j.1.1 (λb q=>y (.inr (⟨j.1.1⟩,b)) p q) j.1.2 q
abbrev lL[zA V](X:QB K V){u v:V}(z:∀i:oX V×oX V,zR u i.1.1->zR i.2.2.1 v->X.S i.1.2.1 i.2.1)(i:bQ V):zR u (bI i)->zR (bJ i) v->X.S (i4 i) (hV i):=Sum.casesOn i (λa p q=>eF X a.1.2.1 (λb q=>z (a.1,b) p q) a.2.1 q) λb p q=>-f5 (λe=>(X.L e b.2.1).toAddMonoidHom) (λa p=>z (a,b.2) p q) b.1.1 p
omit [DecidableEq V] in
lemma jZ[zA V]{M1 M2:V->Type 1}[∀w,y0 (M1 w)][∀w,y0 (M2 w)](Q6:∀{W7 W8},(W7⟶W8)->M1 W8 →+ M1 W7)(Q7:∀{W7 W8},(W7⟶W8)->M2 W8 →+ M2 W7)(τ:∀w,M1 w →+ M2 w)(hτ:∀{W7 W8}(e:W7⟶W8) m,τ W7 (Q6 e m)=Q7 e (τ W8 m)){u:V}(g:∀a:oX V,zR u a.1->M1 a.2.1)(W5:V)(p:zR u W5):τ W5 (f5 Q6 g W5 p)=f5 Q7 (λa p=>τ a.2.1 (g a p)) W5 p:=by simp only[f5,r4,s6,apply_ite (τ W5),t5,hτ]
omit [DecidableEq V] in
lemma l4 [zA V] (X:QB K V) {a b v:V}
  (p:zR a b) (g:∀c:oX V,zR c.2.1 v->X.S b c.1)
  (W6:V) (q:zR W6 v):
  X.l p W6 (eF X b g W6 q)=
   eF X a (λc q=>X.l p c.1 (g c q)) W6 q:=by
 have hlr {v1 v2} (e:v1⟶v2) (m):
   X.l p v2 (X.R e b m)=X.R e a (X.l p v1 m):=by
  simpa only[Quiver.Hom.toPath,rP,x9,LinearMap.id_apply] using
   X.lactPath_ractPath p e.toPath m
 simp only[eF,r4,s6,apply_ite (X.l p W6),t5,hlr]
omit [Fintype V][DecidableEq V][zB V][zG V] in
lemma jA(X:QB K V)(W5:V){a b:V}(q:zR a b)(m:X.S W5 a):@Path.rec V _ a (λ{b} _=>X.S W5 a →+ X.S W5 b) (.id _) (λ_ e ih=>(X.R e W5).toAddMonoidHom.comp ih) b q m=X.rP q W5 m:=by
 induction q with
 | nil=>simp only[rP];rfl
 | cons _ e ih=>exact(z5 (X.R e W5) ih).trans (by rw[rP];rfl)
def l3 [zA V] (X:QB K V) (W5 v W6:V) (q:zR W6 v):
  (∀b:oX V,zR b.2.1 v->X.S W5 b.1) →+ X.S W5 W6:=
 mk' (λg=>eF X W5 g W6 q) λa b=>by
  have hi {c:Prop}[Decidable c] (x y:X.S W5 W6):
    (if c then x+y else 0)=(if c then x else 0)+if c then y else 0:=by
   split_ifs <;> [rfl;exact(t9 0).symm]
  refine(z6 (· - ·)
   (zC λ_ _=>zC λ_ _=>(zC λ_ _=>hi _ _).trans o1)
   (zC λ_ _=>(zC λ_ _=>(X.R _ W5).map_add _ _).trans o1)).trans ?_
  simp only[x7]
  exact(@sub_add_sub_comm (X.S W5 W6) _ _ _ _ _).symm
lemma kQ[zA V](X:QB K V)(u v:V):oM (lL X (u:=
  u) (v:=v))/\∀z,lN X (lL X (u:=u) (v:=v) z)=0:=
 ⟨λa b h=>nJ<|z1 λ⟨ar,br⟩=>z2 λp q=>by
   have hz:eF X ar.2.1 (λb' q'=>(a-b) (ar,b') p q')=0:=
    z2 λW6 j=>
     ((l3 X ar.2.1 v W6 j).map_sub (λb' q'=>a (ar,b') p q')
      (λb' q'=>b (ar,b') p q')).trans
       (nK (z9 (z9 (z9 h (.inl (ar,⟨W6⟩))) p) j))
   exact(z9 (z9 ((gR (X.S ar.2.1)
     (λe=>(X.R e ar.2.1).toAddMonoidHom) v).1
     λb' q'=>(a-b) (ar,b') p q') br) q).symm.trans
    (z8 λw _=>z8 λr _=>(jA X ..).trans ((z5 (X.rP r ar.2.1) (z9 (z9 hz w) _)).trans (t5 _))),
  λz=>z1 λ⟨W5,W6⟩=>z2 λp q=>by
   let actB {W7 W8} (e:W7⟶W8):
     (∀b:oX V,zR b.2.1 v->X.S W8 b.1) →+ _:=
    mk' (λg b q=>X.L e b.1 (g b q)) λ_ _=>z2 λ_ _=>s5 ..
   have hn:l3 X W5 v W6 q
     (-f5 actB (λa p b q=>z (a,b) p q) W5 p)=
     -f5 (λe=>(X.L e W6).toAddMonoidHom) (λa p=>eF X a.2.1 (λb q=>z (a,b) p q) W6 q) W5 p:=
    ((l3 X W5 v W6 q).map_neg _).trans<|z5 Neg.neg<|
     jZ actB (λe=>(X.L e W6).toAddMonoidHom) (l3 X · v W6 q)
      (λe g=>(((by
       simp only[Quiver.Hom.toPath,l];rfl:
       X.L e W6 _=X.l e.toPath W6 _).trans
        (l4 X e.toPath g W6 q)).trans
       (z5 (λk=>eF X _ k W6 q) (z2 λc q'=>by
        simp only[Quiver.Hom.toPath,l];rfl))).symm)
      (λa p b q=>z (a,b) p q) W5 p
   have h0:eF X W5 (λb q'=>-f5 (λe=>(X.L e b.1).toAddMonoidHom)
     (λa p=>z (a,b) p q') W5 p) W6 q=
     l3 X W5 v W6 q (-f5 actB (λa p b q'=>z (a,b) p q') W5 p):=
    z5 (λk=>eF X W5 k W6 q)<|z2 λb q'=>
     z5 Neg.neg<|by
      simp only[f5,Pi.sub_apply,r9,actB,AddMonoidHom.mk'_apply]
      exact(z6 (· - ·) (zC λ_ _=>
       zC λe _=>zC λp1 _=>by
        by_cases hc:p1.cons e=p
        · simp only[hc,↓reduceIte]
        · simp only[hc,↓reduceIte,Pi.zero_apply]) rfl).symm
   exact(z5 (f5 (λe=>(X.L e W6).toAddMonoidHom)
    (λa p=>eF X a.2.1 (λb q=>z (a,b) p q) W6 q) W5 p + ·)
    (h0.trans hn)).trans (oy _)⟩
lemma kP [zA V] (X:QB K V) (u v:V):
  oM (lL X (u:=u) (v:=v))/\
   oK (lL X (u:=u) (v:=v)) (lN X):=by
 refine⟨(kQ X u v).1,λy=>⟨λhy=>?_,by rintro⟨z,rfl⟩;exact(kQ X u v).2 z⟩⟩
 let aL {W7 W8} (e:W7⟶W8):(∀W6,zR W6 v->X.S W8 W6) →+ _:=
  mk' (λf W6 q=>X.L e W6 (f W6 q)) λ_ _=>z2 λ_ _=>s5 ..
 let hR (W5) (f:∀W6,zR W6 v->X.S W5 W6) (b:oX V) (q1:zR b.2.1 v):=
  ∑w,∑q:zR w b.1,X.rP q W5 (f w (q.comp (b.2.2.toPath.comp q1)))
 let εR (W5) (f:∀W6,zR W6 v->X.S W5 W6):=∑W6,∑q,X.rP q W5 (f W6 q)
 have sLv:=eh (X.S · v) (λe=>(X.L e v).toAddMonoidHom) u
 have sR (W5):=gR (X.S W5) (λe=>(X.R e W5).toAddMonoidHom) v
 let εRa (W5):=mk' (εR W5) λ_ _=>
  (zC λ_ _=>(zC λ_ _=>s5 ..).trans o1).trans o1
 let hRa (W5 b q1):=mk' (hR W5 · b q1) λ_ _=>
  (zC λ_ _=>(zC λ_ _=>s5 ..).trans o1).trans o1
 let yL (a:oX V) (p:zR u a.1) (W6:V) (q:zR W6 v):=
  y (.inl (a,⟨W6⟩)) p q
 have yd (W5 p):eF X W5 (λb q=>y (.inr (⟨W5⟩,b)) p q)= -f5 aL yL W5 p:=
  z2 λW6 q=>by
   have hk:lN X y ⟨W5,W6⟩ p q=0:=z9 (z9 (z9 hy ⟨W5,W6⟩) p) q;refine eq_neg_of_add_eq_zero_right (Eq.trans ?_ hk)
   refine z5 (· + eF X W5 (λb q=>y (.inr (⟨W5⟩,b)) p q) W6 q) ?_
   change ((∑W7,∑e,∑p1,if p1.cons e=p then yL ⟨W7,W5,e⟩ p1 else 0) -
    ∑W8,∑e,aL e (yL ⟨W5,W8,e⟩ p)) W6 q=_
   simp only[Pi.sub_apply,r9,aL,AddMonoidHom.mk'_apply]
   exact z6 (· - ·) (zC λ_ _=>
    zC λe _=>zC λp1 _=>by
     by_cases hc:p1.cons e=p
     · simp only[hc,↓reduceIte];rfl
     · simp only[hc,↓reduceIte,Pi.zero_apply]) rfl
 have lr0 {W7 W8 w1 w2} (e:W7⟶W8) (r:zR w1 w2) (m:X.S W8 w1):
   X.rP r W7 (X.L e w1 m)=X.L e w2 (X.rP r W8 m):=by
  simpa only[Quiver.Hom.toPath,l,x9,LinearMap.id_apply] using
   (X.lactPath_ractPath e.toPath r m).symm
 refine⟨λk p q=>hR k.1.2.1 (yL k.1 p) k.2 q,z3 λj p q=>?_⟩
 rcases j with ⟨a,⟨W6⟩⟩ | ⟨⟨W5⟩,b⟩
 ·
  have z (W5 p0):f5 (λe=>(X.L e v).toAddMonoidHom)
    (λa p=>εRa a.2.1 (yL a p)) W5 p0=0:=by
   rw[<-jZ aL (λe=>(X.L e v).toAddMonoidHom) εRa (λe g=>by
     change (∑w,∑r,X.rP r _ (X.L e w (g w r)))=X.L e v (∑w,∑r,X.rP r _ (g w r))
     simp only[s6,lr0]) yL,
    <-neg_eq_iff_eq_neg.mpr (yd W5 p0),r3,neg_eq_zero]
   exact(zC λ_ _=>zC λ_ _=>(jA X ..).symm).trans ((sR W5).2.2.2 λb q=>y (.inr (⟨W5⟩,b)) p0 q)
  have he:εR a.2.1 (yL a p)=0:=
   (z9 (z9 (sLv.1 λa p=>εRa a.2.1 (yL a p)) a) p).symm.trans
    (z8 λw _=>z8 λr _=>by
     let F:X.S w v →+ X.S a.2.1 v:=
      @Path.rec V _ a.2.1 (λ{b} _=>X.S b v →+ X.S a.2.1 v) (.id _) (λ_ e ih=>ih.comp (X.L e v).toAddMonoidHom) w r
     exact(z5 F (z w ((p.cons a.2.2).comp r))).trans F.map_zero)
  have hs:=z9 (z9 ((sR a.2.1).2.1 (yL a p)) W6) q
  have hrp (b q1):hR a.2.1 (yL a p) b q1=∑w,∑r,
    @Path.rec V _ w (λ{c} _=>X.S a.2.1 w →+ X.S a.2.1 c) (.id _)
     (λ_ e ih=>(X.R e a.2.1).toAddMonoidHom.comp ih) b.1 r
     (yL a p w (r.comp (b.2.2.toPath.comp q1))):=
   zC λ_ _=>zC λ_ _=>(jA X ..).symm
  dsimp only[lL];refine Eq.trans ?_ hs;rw[oH]
  refine(t9 _).symm.trans (z6 (· + ·)
   (z6 (· - ·)
    (zC λ_ _=>zC λ_ _=>
     zC λ_ _=>by split_ifs <;> [exact hrp _ _;rfl])
    (zC λ_ _=>zC λ_ _=>z5 (X.R _ a.2.1) (hrp _ _))) ?_)
  have h0:(∑w,∑r,@Path.rec V _ w (λ{c} _=>X.S a.2.1 w →+ X.S a.2.1 c)
    (.id _) (λ_ e ih=>(X.R e a.2.1).toAddMonoidHom.comp ih) v r (yL a p w r))=0:=
   (zC λ_ _=>zC λ_ _=>jA X ..).trans he
  by_cases hk:v=W6
  · subst hk;dsimp only;rw[dif_pos rfl,h0];split_ifs <;> rfl
  · dsimp only;rw[dif_neg hk]
 ·
  have hn:=jZ aL (λe=>(X.L e b.1).toAddMonoidHom) (hRa · b q) (λe g=>by
    change (∑w,∑r,X.rP r _ (X.L e w (g w (r.comp (b.2.2.toPath.comp q)))))=X.L e b.1 (∑w,∑r,X.rP r _ (g w (r.comp (b.2.2.toPath.comp q))))
    simp only[s6,lr0]) yL W5 p
  refine(z5 Neg.neg hn.symm).trans ?_
  rw[<-neg_eq_iff_eq_neg.mpr (yd W5 p),r3,neg_neg]
  exact(zC λ_ _=>zC λ_ _=>
   (jA X ..).symm).trans
    (z9 (z9 ((sR W5).1 λb' q'=>y (.inr (⟨W5⟩,b')) p q') b) q)
lemma mx [zA V] (X:QB K V) (u v:V):
  oK (lN X (u:=u) (v:=v)) ((dG X).p u v)/\
   oL ((dG X).p u v):=by
 let ε:=dG X
 let dL:=@f5 V _ _ _
 let dR (W5):=eF X W5 (v:=v)
 let f1:=lN X (u:=u) (v:=v)
 let P0:=∀i:ULift.{1} (V×V),zR u i.1.1->zR i.1.2 v->
  X.S i.1.1 i.1.2
 let aL {W7 W8} (e:W7⟶W8):(∀W6,zR W6 v->X.S W8 W6) →+ _:=
  mk' (λf W6 q=>X.L e W6 (f W6 q)) λ_ _=>z2 λ_ _=>s5 ..
 let hR (W5) (f:∀W6,zR W6 v->X.S W5 W6) (b:oX V) (q1:zR b.2.1 v):=
  ∑w,∑q:zR w b.1,X.rP q W5 (f w (q.comp (b.2.2.toPath.comp q1)))
 let εR (W5) (f:∀W6,zR W6 v->X.S W5 W6):=∑W6,∑q,X.rP q W5 (f W6 q)
 have sL:=eh _ aL u
 have sR (W5):=gR (X.S W5) (λe=>(X.R e W5).toAddMonoidHom) v
 have hRP (W5) {a b} (q:zR a b) (m):
   @Path.rec V _ a (λ{b} _=>X.S W5 a →+ X.S W5 b) (.id _)
    (λ_ e ih=>(X.R e W5).toAddMonoidHom.comp ih) b q m=X.rP q W5 m:=by
  induction q with
  | nil=>simp only[rP];rfl
  | cons _ e ih=>exact(z5 (X.R e W5) ih).trans (by rw[rP];rfl)
 have hLP {a b} (p:zR a b):∀f W6 q,
   @Path.rec V _ a (λ{b} _=>((W6:V)->zR W6 v->X.S b W6) →+ _)
    (.id _) (λ_ e ih=>ih.comp (aL e)) b p f W6 q=X.l p W6 (f W6 q):=by
  induction p with
  | nil=>intro _ _ _;simp only[l];rfl
  | cons _ e ih=>intro f W6 q;exact(ih (aL e f) W6 q).trans (by rw[l];rfl)
 have dRl {a b} (p:zR a b) (g W6 q):
   X.l p W6 (dR b g W6 q)=dR a (λc q=>X.l p c.1 (g c q)) W6 q:=by
  have hlr {v1 v2} (e:v1⟶v2) (m):
    X.l p v2 (X.R e b m)=X.R e a (X.l p v1 m):=by
   simpa only[Quiver.Hom.toPath,rP,x9,LinearMap.id_apply] using
    X.lactPath_ractPath p e.toPath m
  simp only[dR,r4,s6,apply_ite (X.l p W6),t5,hlr]
 let εRa (W5):=mk' (εR W5) λ_ _=>
  (zC λ_ _=>(zC λ_ _=>s5 ..).trans o1).trans o1
 let iL {N:V->Type 1}[∀w,Zero (N w)] (m:N u) (w) (r:zR u w):N w:=
  if k:u=w then if r=k▸.nil then k▸m else 0 else 0
 let eL (x:P0) (W6) (q:zR W6 v):=∑W5,∑p,X.l p W6 (x ⟨W5,W6⟩ p q)
 have hε0 (f):ε.p u v f=εR u (eL f):=by
  change (∑W5,∑p,∑W6,∑q,X.l p v (X.rP q W5 (f ⟨W5,W6⟩ p q)))=_;simp only[εR,eL,s6,X.lactPath_ractPath]
  exact((zC λW5 _=>o8).trans o8).trans
   (zC λW6 _=>
    (zC λW5 _=>o8 (f:=λp q=>X.rP q u (X.l p W6 (f ⟨W5,W6⟩ p q)))).trans
     (o8 (s:=univ) (t:=univ) (f:=λW5 q=>∑p,X.rP q u (X.l p W6 (f ⟨W5,W6⟩ p q)))))
 refine⟨λx=>⟨λhx=>⟨fun
    | .inl (a,⟨W6⟩)=>λp q=>∑w,∑r,X.l r W6 (x ⟨w,W6⟩ ((p.cons a.2.2).comp r) q)
    | .inr (⟨W5⟩,b)=>λp q=>
        iL (N:=λw=>∀c:oX V,zR c.2.1 v->X.S w c.1) (hR u (eL x)) W5 p b q,
    z1 λ⟨W5,W6⟩=>z2 λp q=>by
      have hr:dR W5 (iL (N:=λw=>∀c:oX V,zR c.2.1 v->X.S w c.1)
          (hR u (eL x)) W5 p) W6 q=
          iL (N:=λw=>∀W6,zR W6 v->X.S w W6) (eL x) W5 p W6 q:=by
        by_cases hu:u=W5 <;> [subst hu;
          exact by
            simp only[iL,s9 hu,dR,eF,Pi.zero_apply,ite_self,
            p3,t5,sub_self]]
        by_cases hp:p= .nil <;> [subst hp;
          exact by
            simp only[iL,↓reduceDIte,t6 hp,dR,eF,Pi.zero_apply,ite_self,
            p3,t5,sub_self]]
        have hs:=z9 (z9 ((sR u).2.1 (eL x)) W6) q
        have h0:εR u (eL x)=0:=(hε0 x).symm.trans hx
        have hrp (b q1):hR u (eL x) b q1=∑w,∑r,
            @Path.rec V _ w (λ{c} _=>X.S u w →+ X.S u c) (.id _)
              (λ_ e ih=>(X.R e u).toAddMonoidHom.comp ih) b.1 r
              (eL x w (r.comp (b.2.2.toPath.comp q1))):=
          zC λ_ _=>zC λ_ _=>(hRP ..).symm
        simp only[iL,↓reduceDIte];refine Eq.trans ?_ hs;rw[oH]
        refine(t9 _).symm.trans (z6 (· + ·)
          (z6 (· - ·)
            (zC λ_ _=>zC λ_ _=>
              zC λ_ _=>by split_ifs <;> [exact hrp _ _;rfl])
            (zC λ_ _=>zC λ_ _=>z5 (X.R _ u) (hrp _ _))) ?_)
        have he:(∑w,∑r,@Path.rec V _ w (λ{b} _=>X.S u w →+ X.S u b)
            (.id _) (λ_ e ih=>(X.R e u).toAddMonoidHom.comp ih) v r (eL x w r))=0:=
          (zC λ_ _=>zC λ_ _=>hRP ..).trans h0
        by_cases hk:v=W6
        · subst hk;dsimp only;rw[dif_pos rfl,he];split_ifs <;> rfl
        · dsimp only;rw[dif_neg hk]
      have hs:=z9 (z9 (z9 (z9
        (sL.2.1 λW5 p W6 q=>x ⟨W5,W6⟩ p q) W5) p) W6) q
      have hrL (a:oX V) (p0:zR u a.1):
          (∑w,∑r,X.l r W6 (x ⟨w,W6⟩ ((p0.cons a.2.2).comp r) q))=
          (∑w,∑r:zR a.2.1 w,
            @Path.rec V _ a.2.1
              (λ{b} _=>((W6:V)->zR W6 v->X.S b W6) →+ _)
              (.id _) (λ_ e ih=>ih.comp (aL e)) w r
              (λW6 q=>x ⟨w,W6⟩ ((p0.cons a.2.2).comp r) q)) W6 q:=by
        simp only[r9,hLP]
      refine(z5 (f5 (λe=>(X.L e W6).toAddMonoidHom) _ W5 p + ·) hr).trans (Eq.trans ?_ hs)
      simp only[Pi.add_apply,Pi.sub_apply,r9]
      refine z6 (· + ·) (z6 (· - ·)
        (zC λ_ _=>zC λ_ _=>
          zC λ_ _=>by
            split_ifs with h
            · exact hrL _ _
            · rfl)
        (zC λ_ _=>zC λ_ _=>
          z5 (X.L _ W6) ((hrL _ _).trans (by simp only[r9])))) ?_
      by_cases hu:u=W5
      ·
        subst hu;by_cases hp:p= .nil
        ·
          subst hp;simp only[iL,↓reduceDIte,↓reduceIte,eL,r9]
          exact zC λw _=>zC λr _=>(hLP r (λW6 q=>x ⟨w,W6⟩ r q) W6 q).symm
        · simp only[iL,↓reduceDIte,t6 hp,Pi.zero_apply]
      · simp only[iL,s9 hu,Pi.zero_apply]⟩,
   by
     rintro⟨y,rfl⟩;refine(hε0 (f1 y)).trans ?_
     let gL (a:oX V) (p:zR u a.1) (W6:V) (q:zR W6 v):=
       y (.inl (a,⟨W6⟩)) p q
     have hdL (W5) (p:zR u W5) (W6) (q:zR W6 v):
         dL aL gL W5 p W6 q=f5 (λe=>(X.L e W6).toAddMonoidHom)
           (λa p=>y (.inl (a,⟨W6⟩)) p q) W5 p:=by
       simp only[dL,f5,Pi.sub_apply,r9,aL,AddMonoidHom.mk'_apply]
       exact z6 (· - ·) (zC λ_ _=>
         zC λe _=>zC λp1 _=>by
           by_cases hc:p1.cons e=p
           · simp only[hc,↓reduceIte];rfl
           · simp only[hc,↓reduceIte,Pi.zero_apply]) rfl
     have hA:(λW6 q=>∑W5,∑p,X.l p W6 (dL aL gL W5 p W6 q))=0:=
       z2 λW6 q=>
         (zC λ_ _=>zC λ_ _=>
           (hLP ..).symm).trans (by
             have h1:=sL.2.1 (dL aL gL);rw[sL.1 gL] at h1
             have h2:=z9 (z9 h1 u) .nil;rw[oH] at h2
             have h3:=add_left_cancel (h2.trans (t9 _).symm)
             dsimp only at h3;rw[dif_pos rfl,if_pos rfl] at h3
             simpa only[r9] using z9 (z9 h3 W6) q)
     have hE:eL (f1 y)=(λW6 q=>∑W5,∑p,X.l p W6 (dL aL gL W5 p W6 q)) +
         λW6 q=>∑W5,∑p,X.l p W6 (dR W5 (λb q=>y (.inr (⟨W5⟩,b)) p q) W6 q):=
       z2 λW6 q=>
         (zC λW5 _=>(zC λp _=>
           ((X.l p W6).map_add _ _).trans
             (z5 (· + X.l p W6
               (dR W5 (λb q=>y (.inr (⟨W5⟩,b)) p q) W6 q))
               (z5 (X.l p W6) (hdL W5 p W6 q).symm))).trans
           o1).trans o1
     refine(z5 (εRa u) hE).trans<|((εRa u).map_add _ _).trans ?_
     rw[hA,t5,t8]
     simp only[dR,l4 X,εRa,AddMonoidHom.mk'_apply,εR,s6]
     have hsw:(∑W6,∑q:zR W6 v,∑W5,∑p:zR u W5,
         X.rP q u (eF X u (λb q=>X.l p b.1 (y (.inr (⟨W5⟩,b)) p q)) W6 q))=
         ∑W5,∑p,∑W6,∑q,X.rP q u (eF X u (λb q=>X.l p b.1
           (y (.inr (⟨W5⟩,b)) p q)) W6 q):=by
       refine((zC λ_ _=>o8).trans o8).trans ?_
       exact zC λ_ _=>(zC λ_ _=>o8).trans o8
     exact hsw.trans<|z8 λW5 _=>z8 λp _=>by
       simpa[hRP] using (sR u).2.2.2 λb q=>X.l p b.1 (y (.inr (⟨W5⟩,b)) p q)⟩,
  λm=>⟨λj p q=>iL (N:=λw=>∀W6,zR W6 v->X.S w W6)
    (λW6 q=>if k:v=W6 then if q=k▸.nil then k▸m else 0 else 0) j.1.1 p j.1.2 q,by
   let m0 (W6:V) (q:zR W6 v):X.S u W6:=
    if k:v=W6 then if q=k▸.nil then k▸m else 0 else 0
   have a0:eL (λj p q=>iL (N:=λw=>∀W6,zR W6 v->X.S w W6)
      m0 j.1.1 p j.1.2 q)=m0:=
    z2 λW6 q=>
      (aE u _ λw k=>z8 λr _=>by
        dsimp only[iL];rw[dif_neg k.symm];exact(X.l r W6).map_zero).trans<|
      (aE (.nil:zR u u) _ λr k=>by
        dsimp only[iL];rw[dif_pos rfl,if_neg k];exact(X.l r W6).map_zero).trans
      (by dsimp only[iL];rw[dif_pos rfl,if_pos rfl];simp only[l];rfl)
   refine(hε0 _).trans ?_;rw[a0]
   exact(zC λ_ _=>zC λ_ _=>(hRP ..).symm).trans ((sR u).2.2.1 m)⟩⟩
omit [zB V][zG V] in
lemma mz{X A B C:QB K V}(Q5:Hom A B)(Q4:Hom B C)(hδ:Hom.comp Q4 Q5=Hom.zero A C){P2 P1 P0:ModuleCat.{1} (w3 K V)ᵐᵒᵖ}[Projective P2][Projective P1][Projective P0]{d2:P2⟶P1}{d1:P1⟶P0}{εm:P0⟶toMod X}(hex:oM d2.hom/\oK d2.hom d1.hom/\ oK d1.hom εm.hom/\oL εm.hom)(f0:toMod C⟶oS K V (toMod X) 0)(c:oL f0.hom)(k:ker f0.hom=range (ai Q4).hom)(f1:ModuleCat.of _ (ker (ai Q4).hom)⟶oS K V (toMod X) 1)(hf1s:oL f1.hom)(hf1k:∀z,f1.hom z=0↔∃w,(ai Q5).hom w=z.1)(f2:ModuleCat.of _ (ker (ai Q5).hom)≅oS K V (toMod X) 2):(∀i:ℕ,3<=i->Subsingleton (zX (toMod X) (oQ K V) i))/\ zN (toMod (cB Q4)≅oS K V (toMod X) 0)/\ zN (toMod (lW Q5 Q4 hδ)≅oS K V (toMod X) 1)/\ zN (toMod (lV Q5)≅oS K V (toMod X) 2):=by
 have mkQ {M N:QB K V} (δ:Hom M N) {E} (f:toMod N⟶E) (hs:oL f.hom)
   (hk:∀x,f.hom x=0↔x∈range (ai δ).hom):
   zN (toMod (cB δ)≅E):=
  let p:Hom N (cB δ):=⟨λ_ _=>zK _,λ_ _ _=>rfl,λ_ _ _=>rfl⟩
  ⟨((ai p).hom.quotKerEquivOfSurjective λq=>by
     choose a ha using λu v=>oB _ (q.val u v)
     exact⟨⟨a⟩,z5 a8.mk<|z2 λu v=>ha u v⟩).symm.toModuleIso ≪≫
   (Submodule.quotEquivOfEq _ _ (SetLike.ext λx=>⟨λh=>(hk x).mpr (by
     choose a ha using λu v=>(nW _).mp (z9 (z9 (z5 a8.val h) u) v)
     exact⟨⟨a⟩,z5 a8.mk<|z2 λu v=>ha u v⟩),
     λh=>let⟨a,e⟩:=(hk x).mp h;e▸z5 a8.mk (z2 λu v=>
       (nW _).mpr ⟨a.val u v,rfl⟩)⟩)).toModuleIso ≪≫
   (f.hom.quotKerEquivOfSurjective hs).toModuleIso⟩
 have eK {M N:QB K V} (δ:Hom M N):
   ∃e:toMod (lV δ)≅.of _ (ker (ai δ).hom),∀x,(e.hom.hom x).1=⟨λu v=>(x.val u v).1⟩:=
  let j:Hom (lV δ) M:=⟨λ_ _=>Submodule.subtype _,λ_ _ _=>rfl,λ_ _ _=>rfl⟩
  ⟨(nU ((ai j).hom.codRestrict _ λx=>
     z5 a8.mk<|z2 λu v=>(x.val u v).2)
   ⟨λ_ _ h=>z5 a8.mk<|z2 λu v=>oq<|
     z9 (z9 (z5 a8.val (z5 Subtype.val h)) u) v,
    λy=>⟨⟨λu v=>⟨y.1.val u v,by
      have hy:(ai δ).hom y.1=0:=y.2
      exact z9 (z9 (z5 a8.val hy) u) v⟩⟩,
      rfl⟩⟩).toModuleIso,λ_=>rfl⟩
 refine⟨λi hi=>⟨λα β=>?_⟩,mkQ _ f0 c λ_=>k▸Iff.rfl,
  let⟨e,he⟩:=eK Q4;mkQ _ (e.hom≫f1)
   (hf1s.comp (ConcreteCategory.bijective_of_isIso e.hom).2) λx=>(hf1k _).trans
   ⟨λ⟨z,h⟩=>⟨z,z5 a8.mk<|z2 λu v=>oq<|
     z9 (z9 (z5 a8.val (h.trans (he x))) u) v⟩,
    λ⟨z,h⟩=>⟨z,(z5 (λy:a8 (lV Q4)=>(⟨λu v=>(y.val u v).1⟩:a8 B)) h).trans (he x).symm⟩⟩,
  let⟨e,_⟩:=eK Q5;⟨e ≪≫f2⟩⟩
 obtain⟨n,rfl⟩:∃n,i=n+3:=⟨i-3,(Nat.sub_add_cancel hi).symm⟩
 have a3:=cM (ModuleCat.ofHom (ker εm.hom).subtype) εm
  (ok<|nM Subtype.prop)
  Subtype.val_injective (λ_=>⟨λh=>⟨⟨_,h⟩,rfl⟩,λ⟨y,h⟩=>h▸y.2⟩) hex.2.2.2
 have a0:=cM d2
  (ModuleCat.ofHom (d1.hom.codRestrict (ker εm.hom) hex.2.2.1.apply_apply_eq_zero))
  (ok<|nM λ_=>oq (hex.2.1.apply_apply_eq_zero _)) hex.1
  (λx=>⟨λh=>(hex.2.1 x).mp (z5 Subtype.val h),
   λ⟨z,h⟩=>by rw[<-h];exact oq (hex.2.1.apply_apply_eq_zero z)⟩)
  λz=>let⟨y,h⟩:=(hex.2.2.1 z.1).mp z.2;⟨y,oq h⟩
 obtain⟨γ,hγ⟩:=Ext.contravariant_sequence_exact₃ a3 _ (α-β)
  (Ext.eq_zero_of_projective _) (add_comm 1 (n+2))
 obtain⟨δ,hδ⟩:=Ext.contravariant_sequence_exact₃ a0 _ γ
  (Ext.eq_zero_of_projective _) (add_comm 1 (n+1))
 rw[Ext.eq_zero_of_projective δ,Ext.comp_zero] at hδ
 rw[<-hδ,Ext.comp_zero] at hγ;exact nJ hγ.symm
omit [zB V][zG V] in
lemma mR {A B C X:QB K V}{d2:toMod A⟶toMod B}{e:toMod B⟶toMod C}
  {ε:Hom C X}{f2:∀{u v},A.S u v->B.S u v}
  {f1:∀{u v},B.S u v->C.S u v}
  (h2e:∀z u v,(d2.hom z).val u v=f2 (z.val u v))
  (h1e:∀y u v,(e.hom y).val u v=f1 (y.val u v))
  (hpt:∀u v,oM (@f2 u v)/\oK (@f2 u v) (@f1 u v)/\oK (@f1 u v) (ε.p u v)/\oL (ε.p u v)):
  oM d2.hom/\oK d2.hom e.hom/\
   oK e.hom (ai ε).hom/\oL (ai ε).hom:=by
 have c {M N:QB K V}{g:a8 M->a8 N}{j:∀u v,M.S u v->N.S u v}
   (hg:∀x u v,(g x).val u v=j u v (x.val u v)) {y:a8 N}
   (hy:∀u v,∃x,j u v x=y.val u v):∃x,g x=y:=by
  choose x hx using hy
  exact⟨⟨x⟩,z5 a8.mk<|z2 λu v=>(hg _ u v).trans (hx u v)⟩
 exact⟨λ_ _ h=>z5 a8.mk<|z2 λu v=>
   (hpt u v).1 (by rw[<-h2e,<-h2e,h]),
  λy=>⟨λh=>c h2e λu v=>
    ((hpt u v).2.1 _).mp (h1e y u v▸z9 (z9 (z5 a8.val h) u) v),
   λ⟨z,h⟩=>h▸z5 a8.mk (z2 λu v=>(h1e (d2.hom z) u v).trans ((h2e z u v).symm▸(hpt u v).2.1.apply_apply_eq_zero _))⟩,
  λx=>⟨λh=>c h1e λu v=>
    ((hpt u v).2.2.1 _).mp (z9 (z9 (z5 a8.val h) u) v),
   by rintro⟨y,rfl⟩;exact z5 a8.mk<|z2 λu v=>
     h1e y u v▸(hpt u v).2.2.1.apply_apply_eq_zero (y.val u v)⟩,
  λm=>c (λ_ _ _=>rfl) λu v=>(hpt u v).2.2.2 (m.val u v)⟩
omit [Fintype V][DecidableEq V] in
lemma m0{e c:Type 1}[y0 c]{u v a b:V}(f:e->c)(g:zR u a->zR b v->e)(p q):(∑p1,∑j,if p1.comp .nil=p/\(Path.nil:zR b b).comp j=q then f (g p1 j) else 0)=f (g p q):=
  by simp[ite_and]
omit [Fintype V][DecidableEq V] in
lemma n6{j c:Type 1}[y0 c]{u v a a' b:V}(f:j->c)(e:a⟶a')(g:zR u a->zR b v->j)(p q):(∑p1,∑k,if p1.comp e.toPath=p/\(Path.nil:zR b b).comp k=q then f (g p1 k) else 0)=∑p1,if p1.cons e=p then f (g p1 q) else 0:=by simp[ite_and]
omit [Fintype V][DecidableEq V] in
lemma n5{k j:Type 1}[y0 j]{u v a b b':V}(f:k->j)(e:b'⟶b)(g:zR u a->zR b v->k)(p q):(∑p1,∑c,if p1.comp .nil=p/\e.toPath.comp c=q then f (g p1 c) else 0)=∑c,if e.toPath.comp c=q then f (g p c) else 0:=
  (aE p _ λ_ h=>by simp[h]).trans (by simp)
omit [DecidableEq V][zB V][zG V] in
lemma kx[zA V]{A:Type 1}[y0 A](W5:V)[∀x,Decidable (x=W5)](F:∀a:oX V,a.2.1=W5->A):(∑a,if h:a.2.1=W5 then F a h else 0)=∑W7,∑e:W7⟶W5,F ⟨W7,W5,e⟩ rfl:=by
 rw[p4];refine zC λW7 _=>(p4 _).trans
  ((r8 W5 (λW8 _ h=>z8 λ_ _=>s9 h) λh=>(h (mem_univ _)).elim).trans (zC λ_ _=>s8 rfl))
omit [DecidableEq V][zB V][zG V] in
lemma kw[zA V]{A:Type 1}[y0 A](W5:V)[∀x,Decidable (x=W5)](F:∀a:oX V,a.1=W5->A):(∑a,if h:a.1=W5 then F a h else 0)=∑W8,∑e:W5⟶W8,F ⟨W5,W8,e⟩ rfl:=by
 rw[p4];refine(r8 W5 (λW7 _ h=>by
   rw[p4];exact z8 λ_ _=>
    z8 λ_ _=>s9 h)
  λh=>(h (mem_univ _)).elim).trans ?_
 rw[p4]
 exact zC λ_ _=>zC λ_ _=>s8 rfl
omit [DecidableEq V][zB V][zG V] in
lemma n4[zA V]{A:Type 1}[y0 A](P:oX V->Prop)[∀a,Decidable (P a)](c:oX V)[∀b,Decidable (b=c)](F:∀a b,P a->b=c->A):(∑a,∑b,if h1:P a then if h2:b=c then F a b h1 h2 else 0 else 0)=∑a,if h1:P a then F a c h1 rfl else 0:=
 zC λa _=>by
  by_cases h:P a
  ·
   simp only[h,↓reduceDIte]
   exact(r8 c (λ_ _ k=>s9 k) λk=>(k (mem_univ _)).elim).trans (s8 rfl)
  · simp[h]
omit [DecidableEq V][zB V][zG V] in
lemma n0[zA V]{A:Type 1}[y0 A](c:oX V)[∀a,Decidable (a=c)](Q:oX V->Prop)[∀b,Decidable (Q b)](F:∀a b,a=c->Q b->A):(∑a,∑b,if h1:a=c then if h2:Q b then F a b h1 h2 else 0 else 0)=∑b,if h2:Q b then F c b rfl h2 else 0:=
 (r8 c (λ_ _ h=>z8 λ_ _=>s9 h) λh=>(h (mem_univ _)).elim).trans (zC λ_ _=>s8 rfl)
open Classical in
def jg [zA V] (X:QB K V) (i:bQ V):
  toMod (aw (K:=K) (X.S (i4 i) (hV i)) (bI i) (bJ i))⟶toMod (gG λj:ULift.{1} (V×V)=>aw (K:=K) (X.S j.1.1 j.1.2) j.1.1 j.1.2):=
 let U0 (j:ULift.{1} (V×V)):=j.1.1;let T0 (j:ULift.{1} (V×V)):=j.1.2
 let W0 (j:ULift.{1} (V×V)):=X.S j.1.1 j.1.2
 @Sum.casesOn _ _ (λi=>
  toMod (aw (K:=K) (X.S (i4 i) (hV i)) (bI i) (bJ i))⟶toMod (gG λj:ULift.{1} (V×V)=>aw (K:=K) (W0 j) (U0 j) (T0 j))) i
  (λa=>gK (K:=K) U0 T0 W0 ⟨(a.1.2.1,a.2.1)⟩ a.1.2.2.toPath .nil .id - gK (K:=K) U0 T0 W0 ⟨(a.1.1,a.2.1)⟩ .nil .nil (X.L a.1.2.2 a.2.1))
  λb=>gK (K:=K) U0 T0 W0 ⟨(b.1.1,b.2.1)⟩ .nil b.2.2.2.toPath .id - gK (K:=K) U0 T0 W0 ⟨(b.1.1,b.2.2.1)⟩ .nil .nil (X.R b.2.2.2 b.1.1)
open Classical in
def jf [zA V] (X:QB K V)
  (k:oX V×oX V):
  toMod (aw (K:=K) (X.S k.1.2.1 k.2.1) k.1.1 k.2.2.1)⟶toMod (gG λi:bQ V=>aw (K:=K) (X.S (i4 i) (hV i)) (bI i) (bJ i)):=
 let W1 (i:bQ V):=X.S (i4 i) (hV i)
 let mk (j:bQ V) (pL:zR k.1.1 (bI j)) (qR:zR (bJ j) k.2.2.1)
   (f:X.S k.1.2.1 k.2.1→ₗ[K]W1 j):
   toMod (aw (K:=K) (X.S k.1.2.1 k.2.1) k.1.1 k.2.2.1)⟶toMod (gG λi:bQ V=>aw (K:=K) (W1 i) (bI i) (bJ i)):=
  gK (K:=K) bI bJ W1 j pL qR f
 (mk (.inl (k.1,⟨k.2.1⟩)) .nil k.2.2.2.toPath .id - mk (.inl (k.1,⟨k.2.2.1⟩)) .nil .nil (X.R k.2.2.2 k.1.2.1)) -
 (mk (.inr (⟨k.1.2.1⟩,k.2)) k.1.2.2.toPath .nil .id - mk (.inr (⟨k.1.1⟩,k.2)) .nil .nil (X.L k.1.2.2 k.2.1))
open Classical in
lemma my [zA V] (X:QB K V):
  let d1:=∑i:bQ V,ai (ct _ i)≫jg X i
  let d2:=∑k:oX V×oX V,ai (ct _ k)≫jf X k
  oM d2.hom/\oK d2.hom d1.hom/\
   oK d1.hom (ai (dG X)).hom/\
   oL (ai (dG X)).hom:=by
 intro d1 d2
 let I0:=ULift.{1} (V×V);let I1:=bQ V
 let U0 (i:I0):=i.1.1;let T0 (i:I0):=i.1.2;let W0 (i:I0):=X.S i.1.1 i.1.2
 let W1 (i:I1):=X.S (i4 i) (hV i)
 let U2 (i:oX V×oX V):=i.1.1;let T2 (i:oX V×oX V):=i.2.2.1
 let W2 (i:oX V×oX V):=X.S i.1.2.1 i.2.1
 let FC {ι:Type 1} (U T:ι->V) (W:ι->Type 1) [∀i,y0 (W i)]
   [∀i,t4 K (W i)] (i):=aw (K:=K) (W i) (U i) (T i)
 have dAp {Z1 Z0:Type 1}[zI Z1][zE Z0]{W7 t1:Z1->V}{w1:Z1->Type 1}
   [∀i,y0 (w1 i)][∀i,t4 K (w1 i)]{W5 t0:Z0->V}{w0:Z0->Type 1}
   [∀j,y0 (w0 j)][∀j,t4 K (w0 j)]
   (f:∀i,toMod (FC W7 t1 w1 i)⟶toMod (gG (FC W5 t0 w0))) (x u v j p q):
   ((∑i,ai (ct _ i)≫f i).hom x).val u v j p q=∑i,((f i).hom ⟨λr s=>x.val r s i⟩).val u v j p q:=
  (z5 (λz:a8 (gG (FC W5 t0 w0))=>z.val u v j p q)
   (mod_sum_hom.2 _ x)).trans
    (s6 (mk' (λz:a8 (gG (FC W5 t0 w0))=>z.val u v j p q) λ_ _=>rfl) _ _)
 have s0 {A:Type 1}{W7 c W5 W6:V} (t:(ULift.up (W7,c):I0)=⟨(W5,W6)⟩->A) (z:A):
   (if h:(ULift.up (W7,c):I0)=⟨(W5,W6)⟩ then t h else z)=
   if h1:W7=W5 then if h2:c=W6 then t (by subst h1 h2;rfl) else z else z:=by
  by_cases h1:W7=W5 <;> by_cases h2:c=W6 <;> simp[h1,h2]
 have sL {A:Type 1}{a a':oX V}{c W6:V}
   (t:(Sum.inl (a,⟨c⟩):I1)= .inl (a',⟨W6⟩)->A) (z:A):
   (if h:(Sum.inl (a,⟨c⟩):I1)= .inl (a',⟨W6⟩) then t h else z)=
   if h1:a=a' then if h2:c=W6 then t (by subst h1 h2;rfl) else z else z:=by
  by_cases h1:a=a' <;> by_cases h2:c=W6 <;> simp[h1,h2]
 have sR {A:Type 1}{W7 W5:V}{b b':oX V}
   (t:(Sum.inr (⟨W7⟩,b):I1)= .inr (⟨W5⟩,b')->A) (z:A):
   (if h:(Sum.inr (⟨W7⟩,b):I1)= .inr (⟨W5⟩,b') then t h else z)=
   if h1:W7=W5 then if h2:b=b' then t (by subst h1 h2;rfl) else z else z:=by
  by_cases h1:W7=W5 <;> by_cases h2:b=b' <;> simp[h1,h2]
 have ms {ι:Type 1}{U T:ι->V}{W:ι->Type 1}[∀i,y0 (W i)]
   [∀i,t4 K (W i)]{ua ta:V}{Wa:Type 1}[y0 Wa][t4 K Wa]
   (a b:(aw (K:=K) Wa ua ta).toMod⟶(gG λi=>aw (W i) (U i) (T i)).toMod)
   (x:a8 (aw Wa ua ta)) (u v j p q):
   ((a-b).hom x).val u v j p q=(a.hom x).val u v j p q-(b.hom x).val u v j p q:=rfl
 have a0 (y:a8 (gG (FC bI bJ W1))) (u v):
   (d1.hom y).val u v=lN X (y.val u v):=
  z1 λ⟨W5,W6⟩=>z2 λp q=>(dAp (jg X) y u v _ p q).trans<|by
   have s1 (P:oX V->Prop) [∀a,Decidable (P a)]
     (F:∀a (x:ULift.{1} V),P a->x.1=W6->X.S W5 W6):
     (∑a,∑x:ULift.{1} V,if h1:P a then if h2:x.1=W6 then F a x h1 h2 else 0 else 0)=
     ∑a,if h1:P a then F a ⟨W6⟩ h1 rfl else 0:=
    zC λa _=>by
     by_cases h1:P a
     ·
      simp only[h1,↓reduceDIte]
      exact(r8 ⟨W6⟩ (λ⟨_⟩ _ k=>s9 λe=>k (z5 ULift.up e)) λk=>(k (mem_univ _)).elim).trans (s8 rfl)
     · simp[h1]
   have s2 (Q:oX V->Prop) [∀b,Decidable (Q b)]
     (F:∀(x:ULift.{1} V) b,x.1=W5->Q b->X.S W5 W6):
     (∑x:ULift.{1} V,∑b,if h1:x.1=W5 then if h2:Q b then F x b h1 h2 else 0 else 0)=
     ∑b,if h2:Q b then F ⟨W5⟩ b rfl h2 else 0:=
    (r8 ⟨W5⟩ (λ⟨_⟩ _ k=>z8 λ_ _=>
      s9 λe=>k (z5 ULift.up e))
     λk=>(k (mem_univ _)).elim).trans (zC λ_ _=>s8 rfl)
   rw[o5];simp only[Fintype.sum_prod_type]
   dsimp only[jg]
   simp only[ms,kL,s0,q7]
   refine z6 (· + ·) (z6 (· - ·) ?_ ?_) (z6 (· - ·) ?_ ?_)
   ·
    refine(s1 _ _).trans<|(kx W5 _).trans ?_
    exact zC λ_ _=>zC λ_ _=>n6 id _ _ p q
   ·
    refine(s1 _ _).trans<|(kw W5 _).trans ?_
    exact zC λ_ _=>zC λe _=>m0 (X.L e W6) _ p q
   ·
    refine(s2 _ _).trans<|(kw W6 _).trans ?_
    exact zC λ_ _=>zC λ_ _=>n5 id _ _ p q
   ·
    refine(s2 _ _).trans<|(kx W6 _).trans ?_
    exact zC λ_ _=>zC λe _=>m0 (X.R e W5) _ p q
 have w (z:a8 (gG (FC U2 T2 W2))) (u v):
   (d2.hom z).val u v=lL X (z.val u v):=
  z3 λj p q=>(dAp (jf X) z u v j p q).trans<|by
   rw[o4];dsimp only[jf];simp only[ms,kL]
   rcases j with ⟨a',⟨W6⟩⟩ | ⟨⟨W5⟩,b'⟩
   ·
    simp only[reduceCtorEq,↓reduceDIte,sub_zero,sL,q7]
    refine z6 (· - ·) ?_ ?_
    ·
     refine(n0 (A:=X.S a'.2.1 W6) a' _ _).trans<|(kw W6 _).trans ?_
     exact zC λ_ _=>zC λ_ _=>n5 id _ _ p q
    ·
     refine(n0 (A:=X.S a'.2.1 W6) a' _ _).trans<|(kx W6 _).trans ?_
     exact zC λ_ _=>zC λe _=>m0 (X.R e a'.2.1) _ p q
   ·
    simp only[reduceCtorEq,↓reduceDIte,sub_zero,zero_sub,sR,q6,o9]
    refine z5 Neg.neg (z6 (· - ·) ?_ ?_)
    ·
     refine(n4 (A:=X.S W5 b'.1) _ b' _).trans<|(kx W5 _).trans ?_
     exact zC λ_ _=>zC λ_ _=>n6 id _ _ p q
    ·
     refine(n4 (A:=X.S W5 b'.1) _ b' _).trans<|(kw W5 _).trans ?_
     exact zC λ_ _=>zC λe _=>m0 (X.L e b'.1) _ p q
 exact mR w a0 λu v=>⟨(kP X u v).1,(kP X u v).2,mx X u v⟩
lemma na {w ta W5 W6:V}{Wa Wb:Type 1} (pL:zR w W5) (qR:zR W6 ta)
  (f:Wa->Wb) (g:∀r s,zR w r->zR s ta->Wa)
  (z:Wb->w3 K V):
  (∑a:ei w,∑b:iY ta,aF ⟨w,a.1,a.2⟩ ⟨b.1,ta,b.2⟩ (z (f (g a.1 b.1 a.2 b.2))*bh pL qR))=
  ∑a:ei W5,∑b:iY W6,
   aF ⟨W5,a.1,a.2⟩ ⟨b.1,W6,b.2⟩ (z (f (g a.1 b.1 (pL.comp a.2) (b.2.comp qR)))):=by
 let k (r s) (p0:zR W5 r) (q0:zR s W6):K:=
  aF ⟨W5,r,p0⟩ ⟨s,W6,q0⟩ (z (f (g r s (pL.comp p0) (q0.comp qR))))
 refine(zC λa _=>zC λb _=>
  (lo a b pL qR _).trans (zC λp0 _=>
   zC λq0 _=>
    (by
     split_ifs with h
     · exact z5 (aF _ _) (by rw[h.1,h.2])
     · rfl:_=if pL.comp p0=a.2/\q0.comp qR=b.2 then k a.1 b.1 p0 q0 else 0))).trans ?_
 change _=∑a:ei W5,∑b:iY W6,k a.1 b.1 a.2 b.2
 generalize k=c;simp only[Fintype.sum_sigma]
 refine zC λr _=>?_
 rw[Finset.sum_comm];conv_rhs=>rw[Finset.sum_comm]
 refine zC λs _=>?_
 have s1 (p0:zR W5 r) (q0:zR s W6):
   (∑p1,∑j,if pL.comp p0=p1/\q0.comp qR=j then c r s p0 q0 else 0)=c r s p0 q0:=
  (aE (pL.comp p0) _ λ_ h=>z8 λ_ _=>t6 λe=>h e.1.symm).trans ((aE (q0.comp qR) _ λ_ h=>t6 λe=>h e.2.symm).trans (t7 ⟨rfl,rfl⟩))
 have t1:(∑p1,∑j,∑p0,∑q0,if pL.comp p0=p1/\q0.comp qR=j then c r s p0 q0 else 0)=
   ∑p0,∑p1,∑j,∑q0,if pL.comp p0=p1/\q0.comp qR=j then c r s p0 q0 else 0:=
  (zC λ_ _=>o8).trans o8
 rw[t1];refine zC λp0 _=>?_
 have t2:(∑p1,∑j,∑q0,if pL.comp p0=p1/\q0.comp qR=j then c r s p0 q0 else 0)=
   ∑q0,∑p1,∑j,if pL.comp p0=p1/\q0.comp qR=j then c r s p0 q0 else 0:=
  (zC λ_ _=>o8).trans o8
 rw[t2];exact zC λq0 _=>s1 p0 q0
def bb{c e:V}{W:Type 1}(g:∀r s,zR c r->zR s e->W)(ξ:W->w3 K V):K:=∑a:ei c,∑b:iY e,aF ⟨c,a.1,a.2⟩ ⟨b.1,e,b.2⟩ (ξ (g a.1 b.1 a.2 b.2))
def jB{ι:Type 1}[zE ι](U T:ι->V)(W:ι->Type 1)[∀i,y0 (W i)][∀i,t4 K (W i)](i:ι)(w:W i):a8 (gG λj=>aw (K:=
  K) (W j) (U j) (T j)):=
 (ai (aS (λj=>aw (K:=K) (W j) (U j) (T j)) i)).hom (cGen w)
lemma kz {ι:Type 1}[zI ι][zE ι] (U T:ι->V) (W:ι->Type 1)
  [∀i,y0 (W i)][∀i,t4 K (W i)][∀i,zF K (W i)]
  (g:a8 (gG λi=>du (K:=K) (W i) (U i) (T i)))
  (ψ:toMod (gG λi=>aw (K:=K) (W i) (U i) (T i))⟶oQ K V):
  ((gF U T W).hom.hom g).1 (.mk₀ ψ)=
   ∑i,bb (λr s=>g.val r s i) λw=>bG (ψ.hom (jB U T W i w)):=by
 let FC (i:ι):=aw (K:=K) (W i) (U i) (T i)
 let FD (i:ι):=du (K:=K) (W i) (U i) (T i)
 refine((z5 (λd:ExtDualSpace K V _ 0=>d.1 (.mk₀ ψ))
   (mod_sum_hom.2 (λi=>ai (ct FD i)≫(m9 (W i) (U i) (T i)).hom≫mK (ai (aS FC i))) g)).trans
  (s6 (mk' (λd:ExtDualSpace K V _ 0=>d.1 (.mk₀ ψ)) λ_ _=>rfl) _ _)).trans (zC λi _=>?_)
 change (((g5 (K:=K) (W i) (U i) (T i)).choose).hom _).1
  ((Ext.mk₀ _).comp (.mk₀ ψ) (t8 0))=_
 rw[Ext.mk₀_comp_mk₀];exact(g5 (K:=K) (W i) (U i) (T i)).choose_spec _ _
lemma mN {ι:Type 1}[zE ι]{U T:ι->V}{W:ι->Type 1}
  [∀i,y0 (W i)][∀i,t4 K (W i)]{c e:V}{Wa:Type 1}
  [y0 Wa][t4 K Wa] (j:ι) (pL:zR c (U j))
  (qR:zR (T j) e) (f:Wa→ₗ[K]W j)
  (g:∀r s,zR c r->zR s e->Wa)
  (φ:toMod (gG λi=>aw (K:=K) (W i) (U i) (T i))⟶oQ K V):
  bb g (λw=>bG (φ.hom ((gK U T W j pL qR f).hom (cGen w))))=
   bb (λr s p0 k=>f (g r s (pL.comp p0) (k.comp qR))) λw=>
    bG (φ.hom (jB U T W j w)):=by
 have hm (w):bG (φ.hom ((gK U T W j pL qR f).hom (cGen w)))=
   bG (φ.hom (jB U T W j (f w)))*bh pL qR:=by
  rw[gK,fA (E:=toMod _)];exact iE φ (bh pL qR) (jB U T W j (f w))
 simp only[bb,hm];exact na pL qR f g λw=>bG (φ.hom (jB U T W j w))
lemma mL {ι:Type 1}[zI ι][zE ι]{U T:ι->V}{W:ι->Type 1}[∀i,y0 (W i)][∀i,t4 K (W i)]{E:ModuleCat.{1} (w3 K V)ᵐᵒᵖ}(f:∀i,toMod (aw (K:=
  K) (W i) (U i) (T i))⟶E) (i:ι) (w:W i):
  (∑c,ai (ct (λj=>aw (K:=K) (W j) (U j) (T j)) c)≫f c).hom (jB U T W i w)=(f i).hom (cGen w):=
 (mod_sum_hom.2 _ _).trans<|
  (aE i _ λc h=>(z5 (f c).hom<|z5 a8.mk<|z1 λ_=>z1 λ_=>os h.symm _).trans (t5 _)).trans
   (z5 (f i).hom<|z5 a8.mk<|z2 λ_ _=>r5 ..)
def n7 {ι:Type 1}[zE ι]{U T:ι->V}{W:ι->Type 1}
  [∀i,y0 (W i)][∀i,t4 K (W i)]
  (φ:toMod (gG λi=>aw (K:=K) (W i) (U i) (T i))⟶oQ K V) (i:ι):
  W i →+ w3 K V:=
 let FC (j:ι):=aw (K:=K) (W j) (U j) (T j)
 mk' (λw=>bG (φ.hom (jB U T W i w))) λa b=>
  (z5 (λz=>bG (φ.hom ((ai (aS FC i)).hom z))) (cGen.map_add a b)).trans
   ((z5 (λz=>bG (φ.hom z)) ((ai (aS FC i)).hom.map_add _ _)).trans (φ.hom.map_add _ _))
omit [zG V] in
lemma bar_rpS.{u}{α:Type u}[zI α]{c e:V}{W:Type 1}[y0 W](g:α->∀r s,zR c r->zR s e->W)(ξ:W →+ w3 K V):bb (λr s p q=>∑x,g x r s p q) ξ=∑x,bb (g x) ξ:=by simp only[bb,s6];exact(zC λ_ _=>o8).trans o8
omit [zG V] in
lemma ni{c e:V}{W:Type 1}[y0 W](g1 g2:∀r s,zR c r->zR s e->W)(ξ:W →+ w3 K V):bb (λr s p q=>g1 r s p q-g2 r s p q) ξ=bb g1 ξ-bb g2 ξ:=by simp only[bb,r4,q7]
omit [zG V] in
lemma nh{c e:V}{W:Type 1}(g:∀r s,zR c r->zR s e->W)(ξ₁ ξ₂:W->w3 K V):bb g (λw=>ξ₁ w-ξ₂ w)=bb g ξ₁-bb g ξ₂:=by simp only[bb,r4,q7]
lemma mM {ι:Type 1}{U T:ι->V}{W:ι->Type 1}[∀i,y0 (W i)][∀i,t4 K (W i)]{c e:V}{Wa:Type 1}[y0 Wa][t4 K Wa](a b:toMod (aw (K:=
  K) Wa c e)⟶toMod (gG λi=>aw (K:=K) (W i) (U i) (T i)))
  (g:∀r s,zR c r->zR s e->Wa)
  (ψ:toMod (gG λi=>aw (K:=K) (W i) (U i) (T i))⟶oQ K V):
  bb g (λw=>bG (ψ.hom ((a-b).hom (cGen w))))=
   bb g (λw=>bG (ψ.hom (a.hom (cGen w)))) -
   bb g (λw=>bG (ψ.hom (b.hom (cGen w)))):=
 (z5 (bb g) (z1 λw=>ψ.hom.map_sub (a.hom (cGen w)) (b.hom (cGen w)))).trans (nh g _ _)
omit [zG V] in
lemma ky{Q6:Type}[zI Q6]{Q8:Q6->Type 1}[∀a,zI (Q8 a)]{Q7:Type}[zI Q7]{Q9:Q7->Type 1}[∀a,zI (Q9 a)]{c e:V}{W:Type 1}[y0 W](g1:∀a,Q8 a->∀r s,zR c r->zR s e->W)(g2:∀a,Q9 a->∀r s,zR c r->zR s e->W)(ξ:W →+ w3 K V):bb (λr s p q=>(∑a,∑b,g1 a b r s p q)-∑a,∑b,g2 a b r s p q) ξ=(∑a,∑b,bb (g1 a b) ξ)-∑a,∑b,bb (g2 a b) ξ:=
 (ni _ _ ξ).trans (z6 (· - ·)
  ((bar_rpS _ ξ).trans (zC λa _=>bar_rpS (g1 a) ξ))
  ((bar_rpS _ ξ).trans (zC λa _=>bar_rpS (g2 a) ξ)))
omit [zG V] in
lemma nj [zA V] (X:QB K V) (y:a8 (k7 X))
  (W5 W6:V) (ξ:X.S W5 W6 →+ w3 K V):
  bb (λr s p q=>(gn X).p r s (y.val r s) W5 p W6 q) ξ=
   ((∑W7,∑e:W7⟶W5,bb (λr s p q=>(y.val r s).1 ⟨W7,W5,e⟩ (e.toPath.comp p) W6 q) ξ) - ∑W8,∑e:W5⟶W8,bb (λr s p q=>X.L e W6 ((y.val r s).1 ⟨W5,W8,e⟩ p W6 q)) ξ) +
   ((∑c,∑e:W6⟶c,bb (λr s p q=>(y.val r s).2 W5 p ⟨W6,c,e⟩ (q.cons e)) ξ) -
    ∑j,∑e:j⟶W6,bb (λr s p q=>X.R e W5 ((y.val r s).2 W5 p ⟨j,W6,e⟩ q)) ξ):=by
 have ha:bb (λr s p q=>(gn X).p r s (y.val r s) W5 p W6 q) ξ=
   bb (λr s p q=>(cj (dr X)).p r s (y.val r s).1 W5 p W6 q) ξ +
   bb (λr s p q=>(bq X).p W5 s ((y.val r s).2 W5 p) W6 q) ξ:=by
  change bb (λr s p q=>(cj (dr X)).p r s (y.val r s).1 W5 p W6 q +(bq X).p W5 s ((y.val r s).2 W5 p) W6 q) ξ=_
  simp only[bb,s5,x7]
 have s2q {β:V->Type 1}[∀a,zI (β a)] (s:V)
   (k:∀a,β a->∀w,zR s w->X.S W5 w) (q:zR s W6):
   (∑a,∑b,k a b) W6 q=∑a,∑b,k a b W6 q:=by
  simp only[r9]
 have eL (r s p q):(cj (dr X)).p r s (y.val r s).1 W5 p W6 q=
   (∑W7,∑e:W7⟶W5,(y.val r s).1 ⟨W7,W5,e⟩ (e.toPath.comp p) W6 q) -
   ∑W8,∑e:W5⟶W8,X.L e W6 ((y.val r s).1 ⟨W5,W8,e⟩ p W6 q):=
  z6 (· - ·) (s2q s (λW7 (e:W7⟶W5)=>
    (y.val r s).1 ⟨W7,W5,e⟩ (e.toPath.comp p)) q)
   (s2q s (λW8 (e:W5⟶W8) v' q'=>X.L e v' ((y.val r s).1 ⟨W5,W8,e⟩ p v' q')) q)
 exact ha.trans (z6 (· + ·) ((z5 (bb · ξ) (z3 λr s p=>z1 λq=>eL r s p q)).trans (ky _ _ ξ)) (ky _ _ ξ))
omit [zG V] in
lemma mO[zA V](X:QB K V)(z:a8 (kK X)):(∀W7 W8 (ea:W7⟶W8) W6 (ξ:X.S W8 W6 →+ w3 K V),bb (λr s p q=>(bq X).p W8 s (z.val r s ⟨W7,W8,ea⟩ p) W6 q) ξ=(∑e,∑eb:W6⟶e,bb (λr s p q=>z.val r s ⟨W7,W8,ea⟩ p ⟨W6,e,eb⟩ (q.cons eb)) ξ) -∑c,∑eb:c⟶W6,bb (λr s p q=>X.R eb W8 (z.val r s ⟨W7,W8,ea⟩ p ⟨c,W6,eb⟩ q)) ξ)/\ (∀W5 c e (eb:c⟶e) (ξ:X.S W5 c →+ w3 K V),bb (λr s p q=>-((cj (dq X)).p r s (z.val r s) W5 p ⟨c,e,eb⟩ q)) ξ=-((∑W7,∑ea:W7⟶W5,bb (λr s p q=>z.val r s ⟨W7,W5,ea⟩ (ea.toPath.comp p) ⟨c,e,eb⟩ q) ξ) -∑W8,∑ea:W5⟶W8,bb (λr s p q=>X.L ea c (z.val r s ⟨W5,W8,ea⟩ p ⟨c,e,eb⟩ q)) ξ)):=by
 have s2q {β:V->Type 1}[∀a,zI (β a)] (W5 s c e:V) (eb:c⟶e)
   (k:∀a,β a->∀b:oX V,zR s b.2.1->X.S W5 b.1)
   (q:zR s e):
   (∑a,∑b,k a b) ⟨c,e,eb⟩ q=∑a,∑b,k a b ⟨c,e,eb⟩ q:=by
  simp only[r9]
 refine⟨λ_ _ _ _ ξ=>ky _ _ ξ,λW5 c e eb ξ=>?_⟩
 refine(by
  simp only[bb,r3,q6]:
   _= -bb (λr s p q=>(cj (dq X)).p r s (z.val r s) W5 p ⟨c,e,eb⟩ q) ξ).trans
  (z5 Neg.neg<|(z5 (bb · ξ) (z3 λr s p=>
   z1 λq=>z6 (· - ·)
    (s2q W5 s c e eb (λW7 (ea:W7⟶W5)=>z.val r s ⟨W7,W5,ea⟩ (ea.toPath.comp p)) q)
    (s2q W5 s c e eb (λW8 (ea:W5⟶W8) b q'=>X.L ea b.1 (z.val r s ⟨W5,W8,ea⟩ p b q')) q))).trans (ky _ _ ξ))
open Classical in
lemma nl [zA V] (X:QB K V) (y:a8 (k7 X)) (φ:toMod (gG λi:ULift.{1} (V×V)=>aw (K:=
   K) (X.S i.1.1 i.1.2) i.1.1 i.1.2)⟶oQ K V):
  (∑i:ULift.{1} (V×V),bb (λr s p q=>(gn X).p r s (y.val r s) i.1.1 p i.1.2 q) λw=>bG (φ.hom (jB (λj:ULift.{1} (V×V)=>j.1.1) (·.1.2) (λj=>X.S j.1.1 j.1.2) i w)))=
  ∑i:bQ V,bb (λr s=>@Sum.casesOn _ _
    (λj:bQ V=>zR (bI j) r->zR s (bJ j)->X.S (i4 j) (hV j)) i
    (λa p q=>(y.val r s).1 a.1 p a.2.1 q) (λb p q=>(y.val r s).2 b.1.1 p b.2 q))
   λw=>bG (φ.hom ((jg X i).hom (cGen w))):=by
 have su0 (k:ULift.{1} (V×V)->K):∑x,k x=∑a,k ⟨a⟩:=
  (Equiv.ulift.symm.sum_comp k).symm
 have su1 (k:ULift.{1} V->K):∑x,k x=∑a,k ⟨a⟩:=(Equiv.ulift.symm.sum_comp k).symm
 refine((su0 _).trans<|(o4 _).trans<|
  (zC λW5 _=>(zC λW6 _=>
   nj X y W5 W6 (n7 φ ⟨W5,W6⟩)).trans
   o1).trans o1).trans ?_
 dsimp only[bQ,jg]
 simp only[Fintype.sum_sum_type,Fintype.sum_prod_type,su1,mM,mN,nQ,q9,Path.comp_nil,q5,o9,p4]
 have e {β:V->Type 1}[∀a,zI (β a)] (c:V->∀a,β a->K):
   (∑W6,∑a,∑b,c W6 a b)=∑a,∑b,∑W6,c W6 a b:=
  Finset.sum_comm.trans (zC λ_ _=>o8)
 refine z6 (· + ·)
  (z6 (· - ·)
   ((zC λW5 _=>e _).trans o8)
   (zC λW5 _=>e _))
  (z6 (· - ·) rfl (zC λ_ _=>o8))
open Classical in
lemma nk [zA V] (X:QB K V) (z:a8 (kK X)) (φ:toMod (gG λi:bQ V=>aw (K:=
   K) (X.S (i4 i) (hV i)) (bI i) (bJ i))⟶oQ K V):
  (∑i:bQ V,bb (λr s=>@Sum.casesOn _ _
    (λj:bQ V=>zR (bI j) r->zR s (bJ j)->X.S (i4 j) (hV j)) i
    (λa p q=>((gI X).p r s (z.val r s)).1 a.1 p a.2.1 q)
    (λb p q=>((gI X).p r s (z.val r s)).2 b.1.1 p b.2 q))
   λw=>bG (φ.hom (jB bI bJ (λj=>X.S (i4 j) (hV j)) i w)))=
  ∑k:oX V×oX V,bb (λr s p q=>z.val r s k.1 p k.2 q) λw=>
   bG (φ.hom ((jf X k).hom (cGen w))):=by
 have su1 (k:ULift.{1} V->K):∑x,k x=∑a,k ⟨a⟩:=(Equiv.ulift.symm.sum_comp k).symm
 dsimp only[bQ,jf]
 simp only[Fintype.sum_sum_type,Fintype.sum_prod_type,su1,mM,mN,nQ,q9,Path.comp_nil,q5,o9,p4]
 refine(z6 (· + ·)
  (zC λW7 _=>zC λW8 _=>zC λea _=>zC λW6 _=>(mO X z).1 W7 W8 ea W6 (n7 φ (.inl (⟨W7,W8,ea⟩,⟨W6⟩))))
  (zC λW5 _=>zC λv1 _=>zC λv2 _=>zC λe _=>(mO X z).2 W5 v1 v2 e (n7 φ (.inr (⟨W5⟩,⟨v1,v2,e⟩))))).trans ?_
 have a0 {β:V->Type 1}[∀a,zI (β a)]
   (c:∀v1 v2:V,(v1⟶v2)->∀a:V,β a->K):
   (∑v1:V,∑v2:V,∑e:v1⟶v2,∑a:V,∑b:β a,c v1 v2 e a b)=
    ∑a:V,∑b:β a,∑v1:V,∑v2:V,∑e:v1⟶v2,c v1 v2 e a b:=by
  have s0:(∑v1:V,∑v2:V,∑e:v1⟶v2,∑a:V,∑b:β a,c v1 v2 e a b)=
    ∑a:V,∑v1:V,∑v2:V,∑e:v1⟶v2,∑b:β a,c v1 v2 e a b:=
   (zC λv1 _=>(zC λv2 _=>o8).trans o8).trans o8
  exact s0.trans (zC λa _=>(zC λv1 _=>(zC λv2 _=>o8).trans o8).trans o8)
 simp only[q6,<-sub_eq_add_neg,q7]
 exact z6 (· - ·)
  (z6 (· - ·) rfl (zC λ_ _=>zC λ_ _=>zC λ_ _=>o8))
  (z6 (· - ·)
   ((zC λW5 _=>a0 _).trans o8)
   (zC λW5 _=>a0 _))
open Classical in
lemma ef [zA V] (X:QB K V)
  [∀u v:V,zF K (X.S u v)]:
  (∀i:ℕ,3<=i->Subsingleton (zX (toMod X) (oQ K V) i))/\
  ∀k:Fin 3,zN (toMod (bY X k)≅oS K V (toMod X) k.1):=by
 let I0:=ULift.{1} (V×V);let I2:=oX V×oX V;let I1:=bQ V
 let U0 (i:I0):=i.1.1;let T0 (i:I0):=i.1.2;let W0 (i:I0):=X.S i.1.1 i.1.2
 let W1 (i:I1):=X.S (i4 i) (hV i)
 let U2 (i:I2):=i.1.1;let T2 (i:I2):=i.2.2.1;let W2 (i:I2):=X.S i.1.2.1 i.2.1
 let FC {ι:Type 1} (U T:ι->V) (W:ι->Type 1) [∀i,y0 (W i)]
   [∀i,t4 K (W i)] (i):=aw (K:=K) (W i) (U i) (T i)
 let FD {ι:Type 1} (U T:ι->V) (W:ι->Type 1) [∀i,y0 (W i)]
   [∀i,t4 K (W i)] (i):=du (K:=K) (W i) (U i) (T i)
 have _:=fu (FC U0 T0 W0) λi=>eO (W0 i) (U0 i) (T0 i)
 have _:=fu (FC bI bJ W1)
  λi=>by rcases i with _ | _ <;> exact eO _ _ _
 have _:=fu (FC U2 T2 W2) λi=>eO (W2 i) (U2 i) (T2 i)
 let d1:=∑i,ai (ct (FC bI bJ W1) i)≫jg X i
 let d2:=∑k,ai (ct (FC U2 T2 W2) k)≫jf X k
 have hex:=my X
 have a0 {A B:QB K V} (e:∀u v,A.S u v≃B.S u v)
   (ha:∀u v x y,e u v (x+y)=e u v x+e u v y)
   (hs:∀u v (c:K) x,e u v (c•x)=c•e u v x)
   (hl:∀{a b}(f:a⟶b) v x,e a v (A.L f v x)=B.L f v (e b v x))
   (hr:∀{a b}(f:a⟶b) u x,e u b (A.R f u x)=B.R f u (e u a x)):
   ∃i:toMod A≅toMod B,∀x,i.hom.hom x=⟨λu v=>e u v (x.val u v)⟩:=
  ⟨m3 (cX ⟨λu v=>⟨⟨e u v,ha u v⟩,hs u v⟩,hl,hr⟩ λu v=>(e u v).bijective),λ_=>rfl⟩
 let e1 {r s:V} (g:(k7 X).S r s) (j:I1):
   zR (bI j) r->zR s (bJ j)->W1 j:=
  @Sum.casesOn _ _ (λj:I1=>zR (bI j) r->zR s (bJ j)->W1 j) j (λa p q=>g.1 a.1 p a.2.1 q) λb p q=>g.2 b.1.1 p b.2 q
 obtain⟨i0,aM⟩:=a0 (A:=mG X) (B:=gG (FD U0 T0 W0))
  (λ_ _=>⟨λg i p q=>g i.1.1 p i.1.2 q,λy u p v q=>y ⟨u,v⟩ p q,λ_=>rfl,λ_=>rfl⟩) (λ_ _ _ _=>rfl) (λ_ _ _ _=>rfl) (λ_ _ _=>rfl)
  (λ_ _ _=>rfl)
 obtain⟨i1,hi1⟩:=a0 (A:=k7 X) (B:=gG (FD bI bJ W1))
  (λ_ _=>⟨e1,
   λy=>(λa p v q=>y (.inl (a,⟨v⟩)) p q,λu p b q=>y (.inr (⟨u⟩,b)) p q),
   λ_=>rfl,λ_=>z1 λi=>by rcases i with ⟨_,⟨_⟩⟩ | ⟨⟨_⟩,_⟩ <;> rfl⟩)
  (λ_ _ _ _=>z1 λi=>by rcases i with ⟨_,⟨_⟩⟩ | ⟨⟨_⟩,_⟩ <;> rfl)
  (λ_ _ _ _=>z1 λi=>by rcases i with ⟨_,⟨_⟩⟩ | ⟨⟨_⟩,_⟩ <;> rfl)
  (λ_ _ _=>z1 λi=>by rcases i with ⟨_,⟨_⟩⟩ | ⟨⟨_⟩,_⟩ <;> rfl)
  (λ_ _ _=>z1 λi=>by rcases i with ⟨_,⟨_⟩⟩ | ⟨⟨_⟩,_⟩ <;> rfl)
 obtain⟨i2,aL⟩:=a0 (A:=kK X) (B:=gG (FD U2 T2 W2))
  (λ_ _=>⟨λg i p q=>g i.1 p i.2 q,λy a p b q=>y (a,b) p q,λ_=>rfl,λ_=>rfl⟩) (λ_ _ _ _=>rfl) (λ_ _ _ _=>rfl) (λ_ _ _=>rfl)
  (λ_ _ _=>rfl)
 let pD0:=gF (K:=K) U0 T0 W0
 let pD1:=gF (K:=K) bI bJ W1
 let pD2:=gF (K:=K) U2 T2 W2
 have ad (y:toMod (k7 X)) (φ:toMod (gG (FC U0 T0 W0))⟶oQ K V):
   ((i0 ≪≫pD0).hom.hom ((ai (gn X)).hom y)).1 (.mk₀ φ)=((i1 ≪≫pD1).hom.hom y).1 (.mk₀ (d1≫φ)):=
  ((z5 (λz=>(pD0.hom.hom z).1 (.mk₀ φ)) (aM _)).trans
   (kz U0 T0 W0 _ φ)).trans<|
   ((nl X y φ).trans (zC λi _=>z5 (bb _)<|z1 λw=>(z5 (λu=>bG (φ.hom u)) (mL (jg X) i w)).symm)).trans
    ((z5 (λz=>(pD1.hom.hom z).1 (.mk₀ (d1≫φ))) (hi1 y)).trans (kz bI bJ W1 _ (d1≫φ))).symm
 have a3 (z:toMod (kK X)) (φ:toMod (gG (FC bI bJ W1))⟶oQ K V):
   ((i1 ≪≫pD1).hom.hom ((ai (gI X)).hom z)).1 (.mk₀ φ)=((i2 ≪≫pD2).hom.hom z).1 (.mk₀ (d2≫φ)):=
  ((z5 (λw=>(pD1.hom.hom w).1 (.mk₀ φ)) (hi1 _)).trans
   (kz bI bJ W1 _ φ)).trans<|
   ((nk X z φ).trans (zC λk _=>z5 (bb _)<|z1 λw=>(z5 (λu=>bG (φ.hom u)) (mL (jf X) k w)).symm)).trans
    ((z5 (λw=>(pD2.hom.hom w).1 (.mk₀ (d2≫φ))) (aL z)).trans (kz U2 T2 W2 _ (d2≫φ))).symm
 obtain⟨⟨f0,hf0s,hf0k⟩,⟨f1,hf1s,hf1k⟩,⟨f2,_⟩⟩:=iZ d2 d1
  (ai (dG X)) hex.1 hex.2.1 hex.2.2.1 hex.2.2.2
  (ai (gI X)) (ai (gn X))
  (i0 ≪≫pD0) (i1 ≪≫pD1) (i2 ≪≫pD2) ad a3
 obtain⟨h3,h0,h1,h2⟩:=mz (gI X) (gn X) (ec X)
  hex f0 hf0s hf0k f1 hf1s hf1k f2
 exact⟨h3,fun | ⟨0,_⟩=>h0 | ⟨1,_⟩=>h1 | ⟨2,_⟩=>h2⟩
end
section
open CategoryTheory
variable {K V:Type}[Field K][Quiver.{1} V]
def d0.symm{X Y:QB K V}(e:d0 X Y):d0 Y X:=⟨e.inv,e.hom,e.right_inv,e.left_inv⟩
def d0.trans{X Y Z:QB K V}(e1:d0 X Y)(e2:d0 Y Z):d0 X Z:=
 ⟨e2.hom.comp e1.hom,e1.inv.comp e2.inv,
  λu v x=>(z5 (e1.inv.p u v) (e2.left_inv u v _)).trans (e1.left_inv u v x),
  λu v z=>(z5 (e2.hom.p u v) (e1.right_inv u v _)).trans (e2.right_inv u v z)⟩
def d0.equiv{X Y:QB K V}(e:d0 X Y)(u v:V):X.S u v≃ₗ[K]Y.S u v:=LinearEquiv.ofLinearMap (e.hom.p u v) (e.inv.p u v) (nM (e.right_inv u v)) (nM (e.left_inv u v))
def lP{X Y:QB K V}(f:Hom X Y):Hom (gU X) (gU Y):=⟨λa b=>f.p b.val a.val,λe b=>f.G e b.val,λe a=>f.J e a.val⟩
def ay(X:QB K V):Prop:=∀u v:V,Subsingleton (X.S u v)
lemma j9 {E:Type 1}[y0 E][t4 K E]{z:E}
  (hz:z≠0):∃f:E→ₗ[K]K,f z=1:=by
 let bs:=Module.Basis.ofVectorSpace K E
 have hr:bs.repr z≠0:=λh=>hz (bs.repr.injective (h.trans (t5 bs.repr).symm))
 obtain⟨i,hi⟩:=Finsupp.ne_iff.mp hr
 exact⟨(bs.repr z i)⁻¹•bs.coord i,inv_mul_cancel₀ hi⟩
lemma bN [zI V][zE V]
  [zA V][zB V] (X:QB K V)
  [∀u v:V,zF K (X.S u v)] (k:Fin 3):
  Nontrivial (zX (toMod X) (oQ K V) k.1)↔
    ¬ay (bY X k):=by
 classical
 obtain⟨iso⟩:=(ef X).2 k
 have w:Nontrivial (ExtDualSpace K V (toMod X) k.1)↔
    Nontrivial (a8 (bY X k)):=
  ⟨λ⟨a,b,hab⟩=>⟨iso.inv.hom a,iso.inv.hom b,λh=>hab
     ((z7 (nF iso.inv_hom_id) a).symm.trans ((z5 iso.hom.hom h).trans (z7 (nF iso.inv_hom_id) b)))⟩,
   λ⟨a,b,hab⟩=>⟨iso.hom.hom a,iso.hom.hom b,λh=>hab ((z7 (nF iso.hom_inv_id) a).symm.trans ((z5 iso.inv.hom h).trans (z7 (nF iso.hom_inv_id) b)))⟩⟩
 have e:Nontrivial (zX (toMod X) (oQ K V) k.1)↔
    Nontrivial (ExtDualSpace K V (toMod X) k.1):=by
  constructor
  · rintro⟨x,y,c⟩;obtain⟨f,hfx⟩:=j9 (K:=K) (sub_ne_zero.mpr c);exact⟨⟨f⟩,0,λh=>one_ne_zero (hfx.symm.trans (z7 (z5 ExtDualSpace.func h) (x-y)))⟩
  ·
    rintro⟨⟨f⟩,⟨g⟩,hfg⟩;by_contra h;rw[not_nontrivial_iff_subsingleton] at h
    exact hfg (z5 pe (nM λz=>by
     rw[Subsingleton.elim z 0,t5,t5]))
 rw[e,w]
 constructor
 · rintro⟨x,y,c⟩ hz;exact c (z5 a8.mk (z2 λu v=>(hz u v).elim (x.val u v) (y.val u v)))
 ·
  intro h
  have hex:∃u v,∃a:(bY X k).S u v,a≠0:=by
    by_contra j
    refine h λu v=>Subsingleton.intro λa b=>nJ ?_
    by_contra hab;exact j ⟨u,v,a-b,hab⟩
  obtain⟨u,v,a,ha⟩:=hex
  exact⟨⟨λu' v'=>if hu:u'=u then if hv:v'=v then hu▸hv▸a else 0 else 0⟩,0,
    λheq=>ha (by
     have h0:(if hu:u=u then if hv:v=v then hu▸hv▸a else 0 else 0)=(0:_):=
      z5 (λz:a8 (bY X k)=>z.val u v) heq
     rwa [s8 rfl,s8 rfl] at h0)⟩
end
end QB
namespace QB
section
variable {K V:Type}[Field K][Quiver.{1} V]
def d0.refl(X:QB K V):d0 X X:=⟨Hom.id X,Hom.id X,λ_ _ _=>rfl,λ_ _ _=>rfl⟩
lemma bl{X Y:QB K V}(e:d0 X Y):ay X↔ay Y:=
 ⟨λh u v=>⟨λa b=>by
   rw[<-e.right_inv u v a,<-e.right_inv u v b,(h u v).elim (e.inv.p u v a) _]⟩,
  λh u v=>⟨λa b=>by
   rw[<-e.left_inv u v a,<-e.left_inv u v b,(h u v).elim (e.hom.p u v a) _]⟩⟩
def dM:QB K V where
 S _ _:=ULift.{1} Unit
 A _ _:=zJ
 M _ _:=zJ
 L _ _:=0
 R _ _:=0
 C _ _ _:=rfl
lemma b5:ay (dM (K:=K) (V:=V)):=λ_ _=>by change Subsingleton (ULift.{1} Unit);infer_instance
def cU [zB V]{X Y:QB K V}
  (φ:Hom X Y):Hom (dr X) (dr Y) where
 p r _:=
  {toFun:=λf W6 q=>φ.p r W6 (f W6 q)
   map_add':=λf g=>z2 λW6 q=>s5 _ (f W6 q) (g W6 q)
   map_smul':=λc f=>z2 λW6 q=>s7 _ c (f W6 q)}
 J e _ f:=z2 λW6 q=>φ.J e W6 (f W6 q)
 G _ _ _:=rfl
def el [zB V]{X Y:QB K V}
  (φ:Hom X Y):Hom (dq X) (dq Y) where
 p r _:=
  {toFun:=λf a q=>φ.p r a.1 (f a q)
   map_add':=λf g=>z2 λa q=>s5 _ (f a q) (g a q)
   map_smul':=λc f=>z2 λa q=>s7 _ c (f a q)}
 J e _ f:=z2 λa q=>φ.J e a.1 (f a q)
 G _ _ _:=rfl
lemma dn[zI V][zA V][zB V]{X Y:QB K V}(f:Hom X Y):(cU f).comp (bq X)=(bq Y).comp (el f):=
 Hom.ext λr _ g=>z2 λW6 q=>by change f.p r W6 ((∑v2,∑e:W6⟶v2,g ⟨W6,v2,e⟩ (q.cons e)) - ∑c,∑e:c⟶W6,X.R e r (g ⟨c,W6,e⟩ q))=_;simp only[r4,s6,f.G];rfl
lemma mZ {X Y:QB K V} (hX:∀u v,zF K (X.S u v))
  (c:∀u v,zF K (Y.S u v)) (u v:V):
  zF K ((k4 X Y).S u v):=by
 have:=hX u v;have:=c u v
 change zF K (X.S u v×Y.S u v);infer_instance
lemma mJ {X Y:QB K V} (f:Hom X Y)
  (hX:∀u v,zF K (X.S u v)) (u v:V):
  zF K ((lV f).S u v):=by
 have:=hX u v;change zF K (ker (f.p u v));infer_instance
lemma lD {X Y:QB K V} (f:Hom X Y)
  (hY:∀u v,zF K (Y.S u v)) (u v:V):
  zF K ((cB f).S u v):=by
 have:=hY u v;change zF K (Y.S u v⧸range (f.p u v))
 infer_instance
lemma mU {X Y Z:QB K V} (g:Hom X Y) (f:Hom Y Z)
  (h:Hom.comp f g=Hom.zero X Z) (c:∀u v,zF K (Y.S u v)) (u v:V):
  zF K ((lW g f h).S u v):=by
 have:=c u v;exact lD _ (mJ f c) u v
lemma lC [Finite V][zB V]{X:QB K V}
  (hX:∀u v,zF K (X.S u v)) (u v:V):
  zF K ((e9 X).S u v):=by
 have:=λW5=>hX W5 v
 change zF K (∀W5:V,zR W5 u->X.S W5 v);infer_instance
lemma lB [Finite V][∀u v:V,Finite (u⟶v)]
  [zB V]{X:QB K V}
  (hX:∀u v,zF K (X.S u v)) (u v:V):
  zF K ((e8 X).S u v):=by
 have:=λa:oX V=>hX a.2.1 v
 change zF K (∀a:oX V,zR a.1 u->X.S a.2.1 v);infer_instance
lemma lA [Finite V][zB V]{X:QB K V}
  (hX:∀u v,zF K (X.S u v)) (u v:V):
  zF K ((dr X).S u v):=by
 have:=λW6=>hX u W6
 change zF K (∀W6:V,zR v W6->X.S u W6);infer_instance
lemma lz [Finite V][∀u v:V,Finite (u⟶v)]
  [zB V]{X:QB K V}
  (hX:∀u v,zF K (X.S u v)) (u v:V):
  zF K ((dq X).S u v):=by
 have:=λa:oX V=>hX u a.1
 change zF K (∀a:oX V,zR v a.2.1->X.S u a.1);infer_instance
lemma me[zI V][zA V][zB V]{X:QB K V}(hX:∀u v,zF K (X.S u v))(k:Fin 3)(u v:V):zF K ((bY X k).S u v):=by
 fin_cases k
 · exact lD _ (lC (lA hX)) u v
 ·
  exact mU _ _ (ec X)
   (mZ (lB (lA hX)) (lC (lz hX))) u v
 · exact mJ _ (lB (lz hX)) u v
lemma nn[zB V][zG V](u v:V):zF K ((cz (K:=
  K) (V:=V)).S u v):=by
 change zF K (zR u v->K);infer_instance
def k3 [zE V][zB V]
  [zG V]
  [∀a b:OppV V,zE (zR a b)]:
  d0 (gU (cz (K:=K) (V:=V))) (cz (K:=K) (V:=OppV V)):=
 cX
  {p:=λ_ _=>{toFun:=λf p=>f (a7 p),map_add':=λ_ _=>rfl,map_smul':=λ_ _=>rfl},
   J:=λ{a₁ a₂} e b f=>z1 λp=>by
    let eV:a₂.val⟶a₁.val:=e
    refine x6 (aI a₂ b)
     (λq:zR b.val a₂.val=>if q.cons eV=a7 p then f q else 0)
     (λW9:zR a₂ b=>if e.toPath.comp W9=p then f (a7 W9) else 0)
     λq=>?_
    have hrc:al (q.cons eV)=e.toPath.comp (al q):=by rw[al]
    have hiff:q.cons eV=a7 p↔e.toPath.comp (al q)=p:=
     ⟨λh=>hrc.symm.trans ((z5 al h).trans (aA p)),λh=>(ae (q.cons eV)).symm.trans ((z5 a7 hrc).trans (z5 a7 h))⟩
    change (if q.cons eV=a7 p then f q else 0)=
     if e.toPath.comp (al q)=p then f (a7 (al q)) else 0
    by_cases hc:q.cons eV=a7 p
    · rw[t7 hc,t7 (hiff.mp hc),ae]
    · rw[t6 hc,t6 (mt hiff.mpr hc)],
   G:=λ{b1 b2} e a f=>z1 λp=>by
    let eV:b2.val⟶b1.val:=e
    refine x6 (aI a b1)
     (λq:zR b1.val a.val=>if eV.toPath.comp q=a7 p then f q else 0)
     (λp1:zR a b1=>if p1.cons e=p then f (a7 p1) else 0) λq=>?_
    have c:al eV.toPath=e.toPath:=by rw[Quiver.Hom.toPath,al,al,Path.comp_nil]
    have hiff:eV.toPath.comp q=a7 p↔(al q).cons e=p:=
     ⟨λh=>by
       have h1:=(z5 al h).trans (aA p)
       rw[ff,c] at h1;exact h1,
      λh=>by
       have h1:=z5 a7 h
       rw[a7,ae] at h1;exact h1⟩
    change (if eV.toPath.comp q=a7 p then f q else 0)=
     if (al q).cons e=p then f (a7 (al q)) else 0
    by_cases hc:eV.toPath.comp q=a7 p
    · rw[t7 hc,t7 (hiff.mp hc),ae]
    · rw[t6 hc,t6 (mt hiff.mpr hc)]}
  λ_ _=>nC ⟨λg q=>g (al q),
   λf=>z1 λq=>z5 f (ae q),
   λg=>z1 λp=>z5 g (aA p)⟩
def l8{A B C:Type 1}[y0 A][t4 K A][y0 B][t4 K B][y0 C][t4 K C](i:A→ₗ[K]B)(p:B→ₗ[K]C):Prop:=oM i/\oL p/\(∀a,p (i a)=0)/\∀b,p b=0->∃a,i a=b
def aO{A:ℤ->Type*}[∀n,y0 (A n)][∀n,t4 K (A n)]{a b:ℤ}(h:a=b):A a→ₗ[K]A b:=h▸LinearMap.id
def ed{A:ℤ->Type*}[∀n,y0 (A n)][∀n,t4 K (A n)](d:∀n,A n→ₗ[K]A (n-1))(n:ℤ):A (n+1)→ₗ[K]A n:=(aO (K:=K) (A:=A) (ov n 1)).comp (d (n+1))
def gT{A A':ℤ->Type*}[∀n,y0 (A n)][∀n,t4 K (A n)][∀n,y0 (A' n)][∀n,t4 K (A' n)](d:∀n,A n→ₗ[K]A (n-1))(c:∀n,A' n→ₗ[K]A' (n-1))(f:∀n,A n→ₗ[K]A' n):Prop:=
 ∀n:ℤ,
  (∀x:A n,d n x=0->(∃y':A' (n+1),f n x=ed c n y')->∃y:A (n+1),x=ed d n y)/\
  (∀x':A' n,c n x'=0->∃x:A n,d n x=0/\∃y':A' (n+1),x'-f n x=ed c n y')
lemma mi {A:ℤ->Type 1}[∀n,y0 (A n)][∀n,t4 K (A n)]
  (d:∀n,A n→ₗ[K]A (n-1)) (hd:∀n x,d (n-1) (d n x)=0) (n:ℤ)
  (x:A (n+1)):d n (ed d n x)=0:=by
 have h:=hd (n+1) x
 have c:∀m (hm:m=n) (y:A m),d m y=0->
   d n (aO (K:=K) (A:=A) hm y)=0:=by rintro m rfl _ hy;exact hy
 exact c (n+1-1) (ov n 1) (d (n+1) x) h
lemma lJ {A B:ℤ->Type 1}[∀n,y0 (A n)][∀n,t4 K (A n)]
  [∀n,y0 (B n)][∀n,t4 K (B n)]
  (dA:∀n,A n→ₗ[K]A (n-1)) (dB:∀n,B n→ₗ[K]B (n-1))
  (f:∀n,A n→ₗ[K]B n) (hf:∀n x,dB n (f n x)=f (n-1) (dA n x))
  (n:ℤ) (x:A (n+1)):ed dB n (f (n+1) x)=f n (ed dA n x):=by
 have h:=hf (n+1) x
 have c:∀m (hm:m=n) (y:A m) (z:B m),z=f m y->
   aO (K:=K) (A:=B) hm z=f n (aO (K:=K) (A:=A) hm y):=by
  rintro m rfl _ _ hz;exact hz
 exact c (n+1-1) (ov n 1) _ _ h
structure ac (K V:Type) [Field K][Quiver.{1} V]:Type 2 where
 o:ℤ->QB K V
 d:∀n:ℤ,Hom (o n) (o (n-1))
 dd:∀n:ℤ,Hom.comp (d (n-1)) (d n)=Hom.zero (o n) (o (n-1-1))
structure bc (C D:ac K V):Type 1 where
 f:∀n:ℤ,Hom (C.o n) (D.o n)
 C:∀n:ℤ,Hom.comp (D.d n) (f n)=Hom.comp (f (n-1)) (C.d n)
def mP{C D:ac K V}(φ:bc C D):Prop:=∀u v:V,gT (K:=K) (λn=>(C.d n).p u v) (λn=>(D.d n).p u v) (λn=>(φ.f n).p u v)
def be(C D:ac K V):Prop:=Relation.EqvGen (λA B:ac K V=>∃ φ:bc A B,mP φ) C D
def ah{F:ℤ->QB K V}{a b:ℤ}(h:a=b):Hom (F a) (F b):=h▸Hom.id (F a)
lemma ml{F:ℤ->QB K V}{a b:ℤ}(h:a=b)(u v:V):oN ((ah (K:=
  K) (F:=F) h).p u v):=by
 subst h;exact oi
def aZ(C:ac K V)(n:ℤ):Hom (C.o (n+1)) (C.o n):=Hom.comp (ah (F:=C.o) (ov n 1)) (C.d (n+1))
lemma eo(C:ac K V)(n:ℤ)(u v:V)(y:(C.o (n+1)).S u v):(aZ C n).p u v y=ed (λm=>(C.d m).p u v) n y:=by
 have c:∀m (hm:m=n) (z:(C.o m).S u v),(ah (F:=C.o) hm).p u v z=
   aO (K:=K) (A:=λr=>(C.o r).S u v) hm z:=by rintro m rfl _;rfl
 exact c (n+1-1) (ov n 1) ((C.d (n+1)).p u v y)
lemma iu(C:ac K V)(n:ℤ):Hom.comp (C.d n) (aZ C n)=Hom.zero (C.o (n+1)) (C.o (n-1)):=Hom.ext λu v x=>(z5 ((C.d n).p u v) (eo C n u v x)).trans (mi (λm=>(C.d m).p u v) (λm z=>z5 (λg:Hom _ _=>g.p u v z) (C.dd m)) n x)
def ap(C:ac K V)(n:ℤ):QB K V:=lW (aZ C n) (C.d n) (iu C n)
lemma ld {C D:ac K V} (φ:bc C D) (hφ:mP φ) (n:ℤ):
  zN (d0 (ap C n) (ap D n)):=by
 have c:∀m u v (x:(C.o m).S u v),
   (D.d m).p u v ((φ.f m).p u v x)=(φ.f (m-1)).p u v ((C.d m).p u v x):=
  λm u v x=>z5 (λg:Hom _ _=>g.p u v x) (φ.C m)
 have hcm1:∀u v (y:(C.o (n+1)).S u v),
   (aZ D n).p u v ((φ.f (n+1)).p u v y)=
    (φ.f n).p u v ((aZ C n).p u v y):=λu v y=>by
  rw[eo,eo]
  exact lJ (λm=>(C.d m).p u v) (λm=>(D.d m).p u v)
   (λm=>(φ.f m).p u v) (λm=>c m u v) n y
 let kMap (u v:V):ker ((C.d n).p u v)→ₗ[K]ker ((D.d n).p u v):=
  LinearMap.codRestrict _ (((φ.f n).p u v).comp (Submodule.subtype _)) λx=>
   ny (by
    change (D.d n).p u v ((φ.f n).p u v x.1)=0
    rw[c n,nx x.2,t5])
 let hMap (u v:V):(ap C n).S u v→ₗ[K](ap D n).S u v:=
  mapQ _ _ (kMap u v) λx hx=>by obtain⟨y,rfl⟩:=nv hx;exact nw ⟨(φ.f (n+1)).p u v y,oq (hcm1 u v y)⟩
 refine⟨cX
  {p:=hMap,
   J:=λe v q=>by
    obtain⟨x,rfl⟩:=nY _ q
    exact z5 (Submodule.Quotient.mk (p:=_)) (oq ((φ.f n).J e v x.1)),
   G:=λe u q=>by
    obtain⟨x,rfl⟩:=nY _ q
    exact z5 (Submodule.Quotient.mk (p:=_)) (oq ((φ.f n).G e u x.1))}
  λu v=>⟨λw k h=>?_,λq'=>?_⟩⟩
 ·
  obtain⟨x1,rfl⟩:=nY _ w;obtain⟨x2,rfl⟩:=nY _ k;rw[<-sub_eq_zero] at h;have h':hMap u v (Submodule.Quotient.mk (x1-x2))=0:=by rw[Submodule.Quotient.mk_sub];exact((hMap u v).map_sub _ _).trans h
  clear h;rename' h'=>h;obtain⟨y',hy'⟩:=nv ((nW _).mp h)
  obtain⟨y,hy⟩:=(hφ u v n).1 (x1.1-x2.1) (nx (x1-x2).2)
   ⟨y',((eo D n u v y').symm.trans (z5 Subtype.val hy')).symm⟩
  exact nJ ((nW _).mpr (nw ⟨y,oq ((eo C n u v y).trans hy.symm)⟩))
 ·
  obtain⟨x',rfl⟩:=nY _ q';obtain⟨x,j,y',hy'⟩:=(hφ u v n).2 x'.1 (nx x'.2);refine⟨Submodule.Quotient.mk ⟨x,ny j⟩,?_⟩
  exact eq_of_sub_eq_zero ((nW _).mpr
   (nw ⟨-y',oq (by
    change (aZ D n).p u v (-y')=(φ.f n).p u v x-x'.1
    rw[eo]
    rw[r3,<-hy',neg_sub])⟩))
lemma cv{C D:ac K V}(h:be C D)(n:ℤ):zN (d0 (ap C n) (ap D n)):=by
 induction h with
 | rel _ _ hr=>obtain⟨φ,hφ⟩:=hr;exact ld φ hφ n
 | refl A=>exact⟨d0.refl _⟩
 | symm _ _ _ ih=>obtain⟨e⟩:=ih;exact⟨e.symm⟩
 | trans _ _ _ _ _ ih1 ih2=>obtain⟨e1⟩:=ih1;obtain⟨e2⟩:=ih2;exact⟨e1.trans e2⟩
lemma d2 {C D:ac K V} (φ:bc C D)
  (hbij:∀n u v,oN ((φ.f n).p u v)):be C D:=
 oD C D ⟨φ,λu v n=>by
  let eq (m:ℤ):=nU ((φ.f m).p u v) (hbij m u v)
  have c:∀m x,(D.d m).p u v (eq m x)=eq (m-1) ((C.d m).p u v x):=
   λm x=>z5 (λg:Hom _ _=>g.p u v x) (φ.C m)
  refine⟨λx _ ⟨y',hy'⟩=>⟨(eq (n+1)).symm y',(eq n).injective (by
    exact hy'.trans ((z5 (ed (λm=>(D.d m).p u v) n) ((eq (n+1)).apply_symm_apply y').symm).trans (lJ _ _ _ c n _)))⟩,
   λx' e=>⟨(eq n).symm x',(eq (n-1)).injective (by
    rw[t5,<-c,(eq n).apply_symm_apply,e]),
    0,by change x'-eq n ((eq n).symm x')=_;rw[(eq n).apply_symm_apply,sub_self,
     t5]⟩⟩⟩
def a9 (k:ℤ) (X:QB K V):ac K V where
 o n:=if n=k then X else dM
 d _:=Hom.zero _ _
 dd _:=rfl
lemma iC(k:ℤ)(X:QB K V)(n:ℤ):(a9 k X).d n=Hom.zero _ _:=rfl
def bE (s:ℤ) (C:ac K V):ac K V where
 o n:=C.o (n-s)
 d n:=Hom.comp (ah (by omega:n-s-1=n-1-s)) (C.d (n-s))
 dd n:=Hom.ext λu v x=>by
  have h1:n-1-s=n-s-1:=by omega
  have h2:∀(m m':ℤ)(hm:m=m') (y:(C.o m).S u v),
    (C.d m').p u v ((ah (F:=C.o) hm).p u v y)=
     (ah (F:=C.o) (z5 (· - 1) hm)).p u v ((C.d m).p u v y):=by
   rintro m _ rfl y;rfl
  change (ah _).p u v ((C.d (n-1-s)).p u v
   ((ah h1.symm).p u v ((C.d (n-s)).p u v x)))=0
  rw[h2 _ _ h1.symm]
  have h0:(C.d (n-s-1)).p u v ((C.d (n-s)).p u v x)=0:=
   z5 (λg:Hom _ _=>g.p u v x) (C.dd (n-s))
  rw[h0,t5,t5]
lemma fW (s:ℤ) {C D:ac K V} (h:be C D):
  be (bE s C) (bE s D):=by
 have hc:∀(E:ac K V) u v n y,ed (λm=>((bE s E).d m).p u v) n y=
   ed (λm=>(E.d m).p u v) (n-s) ((ah (F:=E.o) (by omega)).p u v y):=
  λE u v n y=>((by
   rintro _ _ rfl _;rfl:∀p q (h:p=q) (w:(E.o (p-s)).S u v),
    aO (A:=λm=>(E.o (m-s)).S u v) h w=aO (A:=λm=>(E.o m).S u v) (z5 (· - s) h) w) _ _
    (ov n 1) _).trans<|
   (by
    rintro _ _ _ _ rfl rfl rfl _ _;rfl:∀a b c d (e1:a=b) (e2:a-1=c)
    (e3:b-1=d) (e4:c=d) z,
    aO (A:=λm=>(E.o m).S u v) e4 ((ah (F:=E.o) e2).p u v ((E.d a).p u v z))=
    aO (A:=λm=>(E.o m).S u v) e3 ((E.d b).p u v ((ah (F:=E.o) e1).p u v z)))
   _ _ _ _ (by omega) (by omega) (ov _ 1) (z5 (· - s) (ov n 1)) y
 have hd0:∀(E:ac K V) u v n x,((bE s E).d n).p u v x=0↔(E.d (n-s)).p u v x=0:=
  λE u v n x=>⟨λh=>(ml (F:=E.o) (by omega) u v).1 (h.trans (t5 _).symm),
   λh=>by change (ah _).p u v ((E.d _).p u v x)=0;rw[h,t5]⟩
 have cn:∀(E:ac K V) u v {p q} (e:p=q) z,
   (ah (F:=E.o) e).p u v ((ah (F:=E.o) e.symm).p u v z)=z:=
  by rintro _ _ _ _ _ rfl _;rfl
 induction h with
 | refl _=>exact .refl _
 | symm _ _ _ ih=>exact .symm _ _ ih
 | trans _ _ _ _ _ a b=>exact .trans _ _ _ a b
 | rel A B hr=>
  obtain⟨φ,hφ⟩:=hr
  refine .rel _ _ ⟨⟨λn=>φ.f (n-s),λn=>Hom.ext λu v x=>
   (z5 ((ah (F:=B.o) (by omega)).p u v)
    (z5 (λg:Hom _ _=>g.p u v x) (φ.C (n-s)))).trans
     ((by
     rintro _ _ rfl _;rfl:∀p q (e:p=q) z,
     (ah (F:=B.o) e).p u v ((φ.f p).p u v z)=
      (φ.f q).p u v ((ah (F:=A.o) e).p u v z)) _ _ (by omega) _)⟩,
   λu v n=>⟨λx hx ⟨y',hy'⟩=>
     let⟨y,hy⟩:=(hφ u v (n-s)).1 x ((hd0 A u v n x).mp hx) ⟨_,hy'.trans (hc B u v n y')⟩
     ⟨(ah (F:=A.o) (by omega)).p u v y,hy.trans ((z5 _ (cn A u v _ y)).symm.trans (hc A u v n _).symm)⟩,
    λx' j=>let⟨x,hx,y',hy'⟩:=(hφ u v (n-s)).2 x' ((hd0 B u v n x').mp j)
     ⟨x,(hd0 A u v n x).mpr hx,(ah (F:=B.o) (by omega)).p u v y',
      hy'.trans ((z5 _ (cn B u v _ y')).symm.trans (hc B u v n _).symm)⟩⟩⟩
def aG{X Y:QB K V}(h:X=Y):Hom X Y:=h▸Hom.id X
lemma k9{X Y:QB K V}(h:X=Y)(u v:V):oN ((aG h).p u v):=
 by cases h;exact oi
lemma i8(k n:ℤ)(h:n=k)(X:QB K V):(a9 k X).o n=X:=t7 h
def dw(k n:ℤ)(h:n=k)(X:QB K V):Hom X ((a9 k X).o n):=aG (i8 k n h X).symm
def di(k n:ℤ)(h:n=k)(X:QB K V):Hom ((a9 k X).o n) X:=aG (i8 k n h X)
lemma eU(k n:ℤ)(h:n=k)(X:QB K V)(u v:V):oN ((dw k n h X).p u v):=k9 _ u v
lemma dh(k n:ℤ)(h:n=k)(X:QB K V)(u v:V):oN ((di k n h X).p u v):=k9 _ u v
lemma ck(k n:ℤ)(h:n≠k)(X:QB K V)(u v:V):Subsingleton (((a9 k X).o n).S u v):=by dsimp only[a9];rw[if_neg h];exact b5 u v
lemma bD(s k:ℤ)(X:QB K V):be (bE s (a9 k X)) (a9 (k+s) X):=
 d2
  {f:=λn=>if h:n=k+s then
     Hom.comp (dw (k+s) n h X) (di k (n-s) (by omega) X)
    else Hom.zero _ _,
   C:=λn=>Hom.ext λu v z=>by
    have hR:((bE s (a9 k X)).d n).p u v z=0:=
     t5 ((ah (F:=(a9 k X).o) (by omega:n-s-1=n-1-s)).p u v)
    dsimp only[Hom.comp,LinearMap.comp_apply];rw[hR,map_zero];rfl}
  λn u v=>by
   dsimp only;by_cases h:n=k+s
   · rw[s8 h];exact(eU _ _ h X u v).comp (dh _ _ _ X u v)
   ·
    rw[s9 h]
    exact⟨λ_ _ _=>(ck k (n-s) (by omega) X u v).elim _ _,
     λy=>⟨0,(ck (k+s) n h X u v).elim _ y⟩⟩
lemma aN(k:ℤ)(X:QB K V):zN (d0 (ap (a9 k X) k) X):=
 ⟨cX
  {p:=λu v=>liftQ _ (((di k k rfl X).p u v).comp
    (Submodule.subtype _)) λx hx=>by
     obtain⟨y,hy⟩:=nv hx
     have c:x.1=0:=(z5 Subtype.val hy).symm.trans
      (t5 ((ah (F:=(a9 k X).o) (ov k 1)).p u v))
     exact ny
      ((z5 ((di k k rfl X).p u v) c).trans (t5 _)),
   J:=λe v q=>by
    obtain⟨x,rfl⟩:=nY _ q
    exact(di k k rfl X).J e v x.1,
   G:=λe u q=>by
    obtain⟨x,rfl⟩:=nY _ q
    exact(di k k rfl X).G e u x.1}
  λu v=>⟨λw j h=>by
    obtain⟨x1,rfl⟩:=nY _ w
    obtain⟨x2,rfl⟩:=nY _ j
    exact z5 _ (oq ((dh k k rfl X u v).1 h)),
   λy=>by
    obtain⟨x,rfl⟩:=(dh k k rfl X u v).2 y
    exact⟨Submodule.Quotient.mk ⟨x,ny rfl⟩,rfl⟩⟩⟩
lemma cq(k n:ℤ)(hn:n≠k)(X:QB K V):ay (ap (a9 k X) n):=
  λu v=>by
 have hs:=ck k n hn X u v
 refine⟨λj e=>?_⟩
 obtain⟨c,rfl⟩:=nY _ j
 obtain⟨x2,rfl⟩:=nY _ e
 exact z5 Submodule.Quotient.mk (oq (hs.elim c.1 x2.1))
lemma bi(k:ℤ){X Y:QB K V}(e:d0 X Y):be (a9 k X) (a9 k Y):=
 d2
  {f:=λn=>if h:n=k then
     Hom.comp (dw k n h Y) (Hom.comp e.hom (di k n h X))
    else Hom.zero _ _,
   C:=λ_=>Hom.ext λ_ _ _=>by
    dsimp only[Hom.comp,LinearMap.comp_apply];exact(map_zero _).symm}
  λn u v=>by
   dsimp only;by_cases h:n=k
   ·
    rw[s8 h];exact(eU k n h Y u v).comp
     ((e.equiv u v).bijective.comp (dh k n h X u v))
   · rw[s9 h];exact⟨λ_ _ _=>(ck k n h X u v).elim _ _,λy=>⟨0,(ck k n h Y u v).elim _ y⟩⟩
def mC {X Y:QB K V} (f:Hom X Y):Hom Y (cB f) where
 p _ _:=zK _
 J _ _ _:=rfl
 G _ _ _:=rfl
lemma cN (C:ac K V) (k:ℤ)
  (h:∀n:ℤ,n≠k->ay (ap C n)):be C (a9 k (ap C k)):=by
 have j:∀{n},n≠k->∀u v x,(C.d n).p u v x=0->∃y,x=(aZ C n).p u v y:=
  λhn u v x hx=>let⟨y,hy⟩:=nv ((nW _).mp
    ((h _ hn u v).elim (Submodule.Quotient.mk ⟨x,hx⟩) 0));⟨y,z5 Subtype.val hy.symm⟩
 let sub (n:ℤ) u v:Submodule K ((C.o n).S u v):=
  {carrier:={x | (n=k->(C.d n).p u v x=0)/\(n<k->x=0)},
    add_mem':=λha hb=>⟨λe=>by simp[ha.1 e,hb.1 e],λe=>by simp[ha.2 e,hb.2 e]⟩,
    zero_mem':=⟨λ_=>t5 _,λ_=>rfl⟩,
    smul_mem':=λ_ _ ha=>⟨λe=>by simp[ha.1 e],λe=>by simp[ha.2 e]⟩}
 let T:ac K V:=
  ⟨λn=>⟨λu v=>sub n u v,λ_ _=>zJ,λ_ _=>zJ,
    λe v=>((C.o n).L e v).restrict λx hx=>
      ⟨λr=>by rw[(C.d n).J,hx.1 r,t5],λr=>by simp[hx.2 r]⟩,
    λe u=>((C.o n).R e u).restrict λx hx=>
      ⟨λr=>by rw[(C.d n).G,hx.1 r,t5],λr=>by simp[hx.2 r]⟩,
    λ_ _ x=>oq ((C.o n).C _ _ x.1)⟩,
   λn=>⟨λu v=>(((C.d n).p u v).domRestrict _).codRestrict _ λ⟨x,h1,h2⟩=>
      ⟨λ_=>z5 (λg:Hom _ _=>g.p u v x) (C.dd n),λhl=>
        (lt_or_eq_of_le (by omega:n<=k)).elim (λr=>by simp[h2 r]) h1⟩,
    λ_ _ x=>oq ((C.d n).J _ _ x.1),
    λ_ _ x=>oq ((C.d n).G _ _ x.1)⟩,
   λn=>Hom.ext λu v x=>oq (z5 (λg:Hom _ _=>g.p u v x.1) (C.dd n))⟩
 have hTS:∀n u v y,(ed (λm=>(T.d m).p u v) n y).1=(aZ C n).p u v y.1:=
  λn _ _ y=>(by
    rintro _ rfl _;rfl:∀{m}(e:m=n) (z:sub m _ _),
    (aO (K:=K) (A:=λt=>sub t _ _) e z).1=(ah (F:=C.o) e).p _ _ z.1)
    (ov n 1) ((T.d (n+1)).p _ _ y)
 have hCS:∀n u v y,ed (λm=>(C.d m).p u v) n y=(aZ C n).p u v y:=
  λn _ _ y=>(by
    rintro _ rfl _;rfl:∀{m}(e:m=n) z,
    aO (K:=K) (A:=λt=>(C.o t).S _ _) e z=(ah (F:=C.o) e).p _ _ z)
    (ov n 1) ((C.d (n+1)).p _ _ y)
 have c:∀{n},k<n->∀{u v} y,y∈sub n u v:=λ{_} _ {_ _} _=>⟨by omega,by omega⟩
 let qk:Hom (T.o k) (ap C k):=
  ⟨λ_ _=>(zK _).comp ((sub k _ _).subtype.codRestrict _ λx=>x.2.1 rfl),λ_ _ _=>rfl,λ_ _ _=>rfl⟩
 let a0:bc T C:=
  ⟨λn=>⟨λu v=>(sub n u v).subtype,λ_ _ _=>rfl,λ_ _ _=>rfl⟩,λ_=>rfl⟩
 refine .trans _ _ _ (.symm _ _ (.rel _ _ ⟨a0,λu v n=>
  ⟨λx _ ⟨y,hy⟩=>if hl:n<k then ⟨0,oq ((x.2.2 hl).trans
        (z5 Subtype.val (t5 (ed (λm=>(T.d m).p u v) n))).symm)⟩
      else ⟨⟨y,c (by omega) y⟩,
        oq (hy.trans ((hCS n u v y).trans (hTS n u v ⟨y,c (by omega) y⟩).symm))⟩,
   λx hx=>by
     rcases lt_trichotomy n k with hl | rfl | hg
     ·
       obtain⟨y,rfl⟩:=j (ne_of_lt hl) u v x hx
       exact⟨0,t5 ((T.d n).p u v),y,(sub_zero _).trans (hCS n u v y).symm⟩
     ·
       exact⟨⟨x,λ_=>hx,by omega⟩,oq hx,0,
         (sub_self x).trans (t5 (ed (λm=>(C.d m).p u v) n)).symm⟩
     ·
       exact⟨⟨x,c hg x⟩,oq hx,0,(sub_self x).trans (t5 (ed (λm=>(C.d m).p u v) n)).symm⟩⟩⟩))
  (.rel _ _ ⟨⟨λn=>if hk:n=k then
      (dw k n hk _).comp (qk.comp (ah (F:=T.o) hk))
      else Hom.zero _ _,λn=>Hom.ext λu v x=>by
    by_cases hk:n-1=k
    ·
      obtain rfl:n=k+1:=by omega
      let g:=((aZ C k).p u v).codRestrict ((C.d k).p u v).ker
        λz=>z5 (λm:Hom _ _=>m.p u v z) (iu C k)
      have heq:(((ah (F:=T.o) hk).p u v) (((T.d (k+1)).p u v) x)).1=
          (g x.1).1:=
        (by
          rintro _ rfl _;rfl:
          ∀{m}(e:m=k) (z:(T.o m).S u v),((ah (F:=T.o) e).p u v z).1=(ah (F:=C.o) e).p u v z.1)
          hk ((T.d (k+1)).p u v x)
      have ad:g x.1∈(zK g.range).ker:=
        (Submodule.ker_mkQ g.range).symm▸⟨x.1,rfl⟩
      have a3:qk.p u v (((ah (F:=T.o) hk).p u v) (((T.d (k+1)).p u v) x))=0:=
        (z5 (zK g.range) (oq heq)).trans ad
      simp only[Hom.comp,x9,iC,Hom.zero,LinearMap.zero_apply,s8 hk]
      exact((z5 ((dw k _ hk (ap C k)).p u v) a3).trans (t5 ((dw k _ hk (ap C k)).p u v))).symm
    · simp[iC,hk];rfl⟩,λu v n=>by
    let S:=a9 k (ap C k)
    by_cases hk:n=k
    ·
      subst hk;dsimp only;rw[dif_pos rfl]
      let _:=(C.o n).M u v
      have hci:oN ((dw n n rfl (ap C n)).p u v):=
        eU n n rfl _ u v
      exact⟨λx _ ⟨_,hy⟩=>by
          obtain⟨w,hw⟩:=nv ((nW _).mp (hci.1 ((hy.trans (t5 (ed (λm=>(S.d m).p u v) n))).trans (t5 ((dw n n rfl (ap C n)).p u v)).symm)))
          exact⟨⟨w,c (by omega) w⟩,
           oq ((z5 Subtype.val hw).symm.trans (hTS n u v ⟨w,c (by omega) w⟩).symm)⟩,
        λz _=>let⟨q,hq⟩:=hci.2 z;let⟨⟨x,hx⟩,hr⟩:=oB _ q
          ⟨⟨x,λ_=>hx,by omega⟩,oq hx,0,by
           rw[<-hq,<-hr];exact(sub_self _).trans
            (t5 (ed (λm=>(S.d m).p u v) n)).symm⟩⟩
    ·
      have hs:=ck k n hk (ap C k) u v
      exact⟨λx hx _=>(lt_or_gt_of_ne hk).elim
          (λhl=>⟨0,oq ((x.2.2 hl).trans (z5 Subtype.val (t5 (ed (λm=>(T.d m).p u v) n))).symm)⟩)
          λ_=>
          let⟨y,hy⟩:=j hk u v x.1 (z5 Subtype.val hx)
          ⟨⟨y,c (by omega) y⟩,oq (hy.trans (hTS n u v ⟨y,c (by omega) y⟩).symm)⟩,
        λ_ _=>⟨0,t5 ((T.d n).p u v),0,hs.elim ..⟩⟩⟩)
def gv (F0 F1:QB K V->QB K V)
  (F0m:∀{X Y},Hom X Y->Hom (F0 X) (F0 Y))
  (F1m:∀{X Y},Hom X Y->Hom (F1 X) (F1 Y))
  (δ:∀X,Hom (F1 X) (F0 X))
  (h0z:∀{X Y Z}(g:Hom Y Z) (f:Hom X Y),
   Hom.comp g f=Hom.zero X Z->Hom.comp (F0m g) (F0m f)=Hom.zero (F0 X) (F0 Z))
  (h1z:∀{X Y Z}(g:Hom Y Z) (f:Hom X Y),
   Hom.comp g f=Hom.zero X Z->Hom.comp (F1m g) (F1m f)=Hom.zero (F1 X) (F1 Z))
  (hnat:∀{X Y}(f:Hom X Y),Hom.comp (F0m f) (δ X)=Hom.comp (δ Y) (F1m f))
  (C:ac K V):ac K V where
 o n:=k4 (F0 (C.o n)) (F1 (C.o (n-1)))
 d n:=mF (gO (F0m (C.d n)) (δ (C.o (n-1))))
  (gO (Hom.zero _ _) (Hom.neg (F1m (C.d (n-1)))))
 dd n:=Hom.ext λu v ⟨a,b⟩=>zP
  (by
   have hza:=z5 (λg:Hom _ _=>g.p u v a) (h0z _ _ (C.dd n))
   have hnb:=z5 (λg:Hom _ _=>g.p u v b) (hnat (C.d (n-1)))
   change (F0m (C.d (n-1))).p u v ((F0m (C.d n)).p u v a+(δ (C.o (n-1))).p u v b) +
    (δ (C.o (n-1-1))).p u v (0 + -((F1m (C.d (n-1))).p u v b))=0
   rw[s5,t8,r3]
   have c:(F0m (C.d (n-1))).p u v ((F0m (C.d n)).p u v a)=0:=hza
   have e:(F0m (C.d (n-1))).p u v ((δ (C.o (n-1))).p u v b)=
     (δ (C.o (n-1-1))).p u v ((F1m (C.d (n-1))).p u v b):=hnb
   rw[c,e,t8,oy])
  (by
   have j:=z5 (λg:Hom _ _=>g.p u v b) (h1z _ _ (C.dd (n-1)))
   change 0 + -((F1m (C.d (n-1-1))).p u v (0 + -((F1m (C.d (n-1))).p u v b)))=0
   rw[t8,t8,r3,neg_neg];exact j)
lemma ir(F0 F1:QB K V->QB K V)(F0m:∀{X Y},Hom X Y->Hom (F0 X) (F0 Y))(F1m:∀{X Y},Hom X Y->Hom (F1 X) (F1 Y))(δ:∀X,Hom (F1 X) (F0 X))(h0c:∀{X Y Z}(g:Hom Y Z) (f:Hom X Y),F0m (g.comp f)=(F0m g).comp (F0m f))(h1c:∀{X Y Z}(g:Hom Y Z) (f:Hom X Y),F1m (g.comp f)=(F1m g).comp (F1m f))(b0:∀X Y,F0m (Hom.zero X Y)=Hom.zero (F0 X) (F0 Y))(aM:∀X Y,F1m (Hom.zero X Y)=Hom.zero (F1 X) (F1 Y))(hnat:∀{X Y}(f:Hom X Y),(F0m f).comp (δ X)=(δ Y).comp (F1m f))(c1:∀{A B:ac K V}(φ:bc A B),mP φ->∀u v,gT (λn=>(F0m (A.d n)).p u v) (λn=>(F0m (B.d n)).p u v) (λn=>(F0m (φ.f n)).p u v))(c0:∀{A B:ac K V}(φ:bc A B),mP φ->∀u v,gT (λn=>(F1m (A.d n)).p u v) (λn=>(F1m (B.d n)).p u v) (λn=>(F1m (φ.f n)).p u v)){C D:ac K V}(h:be C D):be (gv F0 F1 F0m F1m δ (λ_ _ k=>by rw[<-h0c,k,b0]) (λ_ _ k=>by rw[<-h1c,k,aM]) hnat C) (gv F0 F1 F0m F1m δ (λ_ _ k=>by rw[<-h0c,k,b0]) (λ_ _ k=>by rw[<-h1c,k,aM]) hnat D):=by
 let G:=gv F0 F1 F0m F1m δ (λ_ _ k=>by rw[<-h0c,k,b0])
  (λ_ _ k=>by rw[<-h1c,k,aM]) hnat
 induction h with
 | refl _=>exact .refl _
 | symm _ _ _ ih=>exact .symm _ _ ih
 | trans _ _ _ _ _ a b=>exact .trans _ _ _ a b
 | rel A B hr=>
  obtain⟨φ,hφ⟩:=hr
  have cm0:∀{u v n} x,(F0m (B.d n)).p u v ((F0m (φ.f n)).p u v x)=
    (F0m (φ.f (n-1))).p u v ((F0m (A.d n)).p u v x):=λx=>
   z5 (λg:Hom _ _=>g.p _ _ x) ((h0c _ _).symm.trans ((z5 F0m (φ.C _)).trans (h0c _ _)))
  have cm1:∀{u v n} x,(F1m (B.d n)).p u v ((F1m (φ.f n)).p u v x)=
    (F1m (φ.f (n-1))).p u v ((F1m (A.d n)).p u v x):=λx=>
   z5 (λg:Hom _ _=>g.p _ _ x) ((h1c _ _).symm.trans ((z5 F1m (φ.C _)).trans (h1c _ _)))
  have nt:∀{X Y u v}(f:Hom X Y) x,(F0m f).p u v ((δ X).p u v x)=
    (δ Y).p u v ((F1m f).p u v x):=λf x=>z5 (λg:Hom _ _=>g.p _ _ x) (hnat f)
  refine .rel _ _ ⟨⟨λn=>mF (gO (F0m (φ.f n)) (Hom.zero _ _))
    (gO (Hom.zero _ _) (F1m (φ.f (n-1)))),
   λn=>Hom.ext λu v ⟨a,b⟩=>zP
    (by
     change (F0m (B.d n)).p u v ((F0m (φ.f n)).p u v a+0) +
        (δ (B.o (n-1))).p u v (0+(F1m (φ.f (n-1))).p u v b)=
       (F0m (φ.f (n-1))).p u v ((F0m (A.d n)).p u v a+(δ (A.o (n-1))).p u v b)+0
     simp only[s5,t9,t8,cm0,nt])
    (by
     change (0:(F1 (B.o (n-1-1))).S u v) +
        -((F1m (B.d (n-1))).p u v (0+(F1m (φ.f (n-1))).p u v b))=
       0+(F1m (φ.f (n-1-1))).p u v (0 + -((F1m (A.d (n-1))).p u v b))
     simp only[t8,r3,cm1])⟩,λu v n=>?_⟩
  have q0:=c1 φ hφ u v;have q1:=c0 φ hφ u v
  have e1:=ov n 1;have e2:=ox n 1
  have sp:∀{E:ac K V}(x:((G E).o (n+1)).S u v),
    ed (λm=>((G E).d m).p u v) n x=
     (ed (λm=>(F0m (E.d m)).p u v) n x.1+(δ _).p u v
       (aO (A:=λm=>(F1 (E.o m)).S u v) e1 x.2),
      -(F1m (E.d n)).p u v (aO (A:=λm=>(F1 (E.o m)).S u v) e1 x.2)):=
   λ{E} x=>(by
    rintro _ rfl _ _;exact zP rfl (t8 _):
    ∀{m}(e:m=n) a b,aO (K:=K) (A:=λt=>((G E).o t).S u v) e
     (a+(δ (E.o m)).p u v b,(0:(F1 _).S u v) + -((F1m (E.d m)).p u v b))=
     (aO (K:=K) (A:=λt=>(F0 (E.o t)).S u v) e a +
       (δ _).p u v (aO (K:=K) (A:=λt=>(F1 (E.o t)).S u v) e b),
      -(F1m (E.d n)).p u v (aO (K:=K) (A:=λt=>(F1 (E.o t)).S u v) e b))) e1 _ x.2
  have a3:∀{E:ac K V} y,aO (K:=K) (A:=λt=>(F1 (E.o t)).S u v) e1
    (aO (K:=K) (A:=λt=>(F1 (E.o t)).S u v) e1.symm y)=y:=λ{E} y=>
   (by
    rintro _ rfl _;rfl:∀{m}(e:m=n) z,
    aO (K:=K) (A:=λt=>(F1 (E.o t)).S u v) e (aO (K:=K) (A:=λt=>(F1 (E.o t)).S u v) e.symm z)=z) e1 y
  have lsE:∀(F:QB K V->QB K V)(Fm:∀{X Y},Hom X Y->Hom (F X) (F Y))
    (E:ac K V),(∀y,∃w,ed (λk=>(Fm (E.d k)).p u v) (n-1) w=(Fm (E.d n)).p u v y)/\
    (∀w,∃y,ed (λk=>(Fm (E.d k)).p u v) (n-1) w=(Fm (E.d n)).p u v y):=
   λF Fm E=>⟨λy=>⟨_,(by
    rintro p _ rfl _ _;rfl:∀p q (e:p=q) (h:q-1=p-1) z,
     aO (K:=K) (A:=λt=>(F (E.o t)).S u v) h
       ((Fm (E.d q)).p u v (aO (K:=K) (A:=λt=>(F (E.o t)).S u v) e z))=
       (Fm (E.d p)).p u v z) n _ e2.symm (ov _ 1) y⟩,
    λw=>⟨_,(by
     rintro p _ rfl _ _;rfl:∀p q (e:p=q) (h:p-1=q-1) z,
     aO (K:=K) (A:=λt=>(F (E.o t)).S u v) h ((Fm (E.d p)).p u v z)=(Fm (E.d q)).p u v (aO (K:=K) (A:=λt=>(F (E.o t)).S u v) e z)) _ n e2 (ov _ 1) w⟩⟩
  have c2:∀z,(δ (B.o n)).p u v (ed (λk=>(F1m (B.d k)).p u v) n z)=
    ed (λk=>(F0m (B.d k)).p u v) n ((δ (B.o (n+1))).p u v z):=λz=>
   (by
    rintro _ rfl a b (h:(δ _).p u v a=b);exact h:
    ∀m (e:m=n) (a:(F1 (B.o m)).S u v) (b:(F0 (B.o m)).S u v),
     (δ (B.o m)).p u v a=b->
     (δ (B.o n)).p u v (aO (K:=K) (A:=λt=>(F1 (B.o t)).S u v) e a)=aO (K:=K) (A:=λt=>(F0 (B.o t)).S u v) e b)
    (n+1-1) e1 _ _ (nt (B.d (n+1)) z).symm
  refine⟨λ⟨a,b⟩ hab ⟨⟨u',v'0⟩,huv⟩=>?_,λ⟨a',b'⟩ hab'=>?_⟩
  ·
   have ad:=huv.trans (sp (u',v'0));set v':=aO (K:=K) (A:=λm=>(F1 (B.o m)).S u v) e1 v'0
   have hv:(F1m (φ.f (n-1))).p u v b= -(F1m (B.d n)).p u v v':=
    (t8 _).symm.trans (z5 Prod.snd ad)
   obtain⟨w1,cb⟩:=(lsE F1 F1m B).1 (-v')
   obtain⟨w2,b2⟩:=(q1 (n-1)).1 b
    (neg_eq_zero.mp ((t8 _).symm.trans (z5 Prod.snd hab)))
    ⟨w1,by rwa [cb,r3]⟩
   obtain⟨v0,bd⟩:=(lsE F1 F1m A).2 w2
   obtain⟨c,hc,z',c3⟩:=(q1 n).2 (v'-(F1m (φ.f n)).p u v (-v0))
    (by rw[r4,cm1,r3,<-bd,<-b2,r3,hv,sub_neg_eq_add,oy])
   have hbv:b= -(F1m (A.d n)).p u v (-v0+c):=by rw[s5,hc,t9,r3,neg_neg,<-bd,b2]
   obtain⟨u0,cc⟩:=(q0 n).1 (a-(δ _).p u v (-v0+c))
    (by
       rw[r4,nt,<-neg_eq_iff_eq_neg.mpr hbv,r3,sub_neg_eq_add]
       exact z5 Prod.fst hab)
    ⟨u'+(δ _).p u v z',by
     have cf:(F0m (φ.f n)).p u v a=
        ed (λm=>(F0m (B.d m)).p u v) n u'+(δ (B.o n)).p u v v':=
       (t9 _).symm.trans (z5 Prod.fst ad)
     rw[r4,cf,nt,s5,s5,s5,<-c2,<-c3,r4,r4];abel⟩
   exact⟨(u0,aO (K:=K) (A:=λt=>(F1 (A.o t)).S u v) e1.symm (-v0+c)),
    (zP (by rw[a3,<-cc,ox]) (by rw[a3,<-hbv])).trans (sp _).symm⟩
  ·
   obtain⟨b,hb,w',hw'⟩:=(q1 (n-1)).2 b'
    (neg_eq_zero.mp ((t8 _).symm.trans (z5 Prod.snd hab')))
   obtain⟨j,b3⟩:=(lsE F1 F1m B).2 w'
   have aL:b'-(F1m (φ.f (n-1))).p u v b= -(F1m (B.d n)).p u v (-j):=by rwa [r3,neg_neg,<-b3]
   obtain⟨y1,ca⟩:=(lsE F0 F0m B).1 ((δ _).p u v (-j)-a')
   have bw:(F0m (B.d n)).p u v a'= -((δ (B.o (n-1))).p u v b'):=
    eq_neg_of_add_eq_zero_left (z5 Prod.fst hab')
   have bp:(δ (B.o (n-1))).p u v b' -
     (δ (B.o (n-1))).p u v ((F1m (φ.f (n-1))).p u v b)=
     -((F0m (B.d n)).p u v ((δ (B.o n)).p u v (-j))):=by
    rw[<-r4,aL,r3,nt]
   obtain⟨y2,b1⟩:=(q0 (n-1)).1 ((δ _).p u v b) (by rw[nt,hb,t5])
    ⟨y1,by rw[ca,r4,bw,nt,<-neg_eq_iff_eq_neg.mpr bp];abel⟩
   obtain⟨a0,br⟩:=(lsE F0 F0m A).2 (-y2)
   obtain⟨c,hc,u',cd⟩:=(q0 n).2 (a'-(F0m (φ.f n)).p u v a0-(δ _).p u v (-j))
    (by
        rw[r4,r4,cm0,<-br,r3,r3,<-b1,nt,bw,
        <-neg_eq_iff_eq_neg.mpr bp];abel)
   exact⟨(a0+c,b),zP (by
        change (F0m (A.d n)).p u v (a0+c)+(δ (A.o (n-1))).p u v b=0
        rw[s5,hc,t9,<-br,r3,<-b1,oz])
     (by
        change (0:(F1 _).S u v) + -((F1m (A.d (n-1))).p u v b)=0
        rw[hb,neg_zero,t9]),
    (u',aO (K:=K) (A:=λt=>(F1 (B.o t)).S u v) e1.symm (-j)),
    (Eq.trans (zP
     (by
        change a'-((F0m (φ.f n)).p u v (a0+c)+0)=_
        dsimp only;rw[a3,add_zero,map_add,<-cd];abel)
     (by
        change b'-(0+(F1m (φ.f (n-1))).p u v b)=_
        dsimp only;rw[a3,zero_add];exact aL)) (sp _).symm)⟩
lemma pi_qimap.{u}{ι:Type u}{A A':ι->ℤ->Type 1}
  [∀i n,y0 (A i n)][∀i n,t4 K (A i n)]
  [∀i n,y0 (A' i n)][∀i n,t4 K (A' i n)]
  (d:∀i n,A i n→ₗ[K]A i (n-1)) (k:∀i n,A' i n→ₗ[K]A' i (n-1))
  (f:∀i n,A i n→ₗ[K]A' i n) (h:∀i,gT (K:=K) (d i) (k i) (f i)):
  gT (K:=K) (A:=λn=>∀i,A i n) (A':=λn=>∀i,A' i n)
   (λn=>LinearMap.pi λi=>(d i n).comp (LinearMap.proj (R:=K) i))
   (λn=>LinearMap.pi λi=>(k i n).comp (LinearMap.proj (R:=K) i))
   (λn=>⟨⟨λg i=>f i n (g i),λx y=>z1 λi=>s5 (f i n) (x i) (y i)⟩,
   λc x=>z1 λi=>s7 (f i n) c (x i)⟩):=λn=>by
 have hls:∀(B:ι->ℤ->Type 1) [∀i m,y0 (B i m)][∀i m,t4 K (B i m)]
   (e:∀i m,B i m→ₗ[K]B i (m-1)) (y:∀i,B i (n+1)) i,
   ed (K:=K) (A:=λm=>∀j,B j m)
    (λm=>LinearMap.pi λj=>(e j m).comp (LinearMap.proj j)) n y i=
    ed (K:=K) (e i) n (y i):=λB _ _ e y i=>
  (λ{m}(hm:m=n) (g:∀j,B j m)=>by
   cases hm;rfl:
   ∀{m}(hm:m=n) (g:∀j,B j m),aO (K:=K) (A:=λt=>∀j,B j t) hm g i=aO (K:=K) (A:=B i) hm (g i)) (ov n 1)
   (λj=>e j (n+1) (y j))
 exact⟨λx hx ⟨y',hy'⟩=>by
   choose y hy using λi=>(h i n).1 (x i) (z9 hx i) ⟨y' i,(z9 hy' i).trans (hls A' k y' i)⟩
   exact⟨y,z1 λi=>(hy i).trans (hls A d y i).symm⟩,
  λx' w=>by
   choose y hy z hz using λi=>(h i n).2 (x' i) (z9 w i)
   exact⟨y,funext hy,z,z1 λi=>(hz i).trans (hls A' k z i).symm⟩⟩
def gE {W U T:Type 1}[y0 W][t4 K W]
  [y0 U][t4 K U][y0 T][t4 K T] (g:U→ₗ[K]T):
  (W→ₗ[K]U)→ₗ[K](W→ₗ[K]T) where
 toFun f:=g.comp f
 map_add' _ _:=nM λ_=>s5 g _ _
 map_smul' c f:=nM λx=>g.map_smul c (f x)
lemma lw {W:Type 1}[y0 W][t4 K W]
  {A A':ℤ->Type 1}[∀n,y0 (A n)][∀n,t4 K (A n)]
  [∀n,y0 (A' n)][∀n,t4 K (A' n)]
  (d:∀n,A n→ₗ[K]A (n-1)) (d':∀n,A' n→ₗ[K]A' (n-1))
  (f:∀n,A n→ₗ[K]A' n) (h:gT (K:=K) d d' f):
  gT (K:=K) (A:=λm=>W→ₗ[K]A m) (A':=λm=>W→ₗ[K]A' m)
   (λn=>gE (K:=K) (W:=W) (d n))
   (λn=>gE (K:=K) (W:=W) (d' n))
   (λn=>gE (K:=K) (W:=W) (f n)):=λn=>by
 have hls:∀(B:ℤ->Type 1) [∀m,y0 (B m)][∀m,t4 K (B m)]
   (e:∀m,B m→ₗ[K]B (m-1)) (q:W→ₗ[K]B (n+1)) (w:W),
   ed (K:=K) (A:=λm=>W→ₗ[K]B m)
    (λm=>gE (K:=K) (W:=W) (e m)) n q w=
    ed (K:=K) e n (q w):=λB _ _ e q w=>
  (by
   rintro m rfl _;rfl:∀m (hm:m=n) (z:W→ₗ[K]B m),
   aO (K:=K) (A:=λr=>W→ₗ[K]B r) hm z w=aO (K:=K) (A:=B) hm (z w)) (n+1-1) (ov n 1) _
 let bs:=Module.Basis.ofVectorSpace K W
 refine⟨λg hg ⟨q',hq'⟩=>?_,λg' c=>?_⟩
 ·
  have ch:=λi=>(h n).1 (g (bs i)) (z7 hg (bs i))
   ⟨q' (bs i),(z7 hq' (bs i)).trans (hls A' d' q' (bs i))⟩
  let k:W→ₗ[K]A (n+1):=bs.constr K λi=>(ch i).choose
  exact⟨k,bs.ext λi=>((ch i).choose_spec.trans
   (z5 (ed d n) (bs.constr_basis K (λj=>(ch j).choose) i).symm)).trans
    (hls A d k (bs i)).symm⟩
 ·
  have ch:=λi=>(h n).2 (g' (bs i)) (z7 c (bs i))
  refine⟨bs.constr K λi=>(ch i).choose,bs.ext λi=>by
    change d n ((bs.constr K _) (bs i))=0
    rw[bs.constr_basis];exact(ch i).choose_spec.1,
   bs.constr K λi=>(ch i).choose_spec.2.choose,bs.ext λi=>?_⟩
  rw[hls A' d'];change g' (bs i)-f n ((bs.constr K _) (bs i))=
   ed d' n ((bs.constr K _) (bs i))
  rw[bs.constr_basis,bs.constr_basis];exact(ch i).choose_spec.2.choose_spec
def aj[zI V][zA V][zB V]:ac K V->ac K V:=
 gv e9 e8 bX d8 cj
  (λ_ _ h=>Hom.ext λ_ s x=>z2 λW5 p=>z5 (λk:Hom _ _=>k.p W5 s (x W5 p)) h)
  (λ_ _ h=>Hom.ext λ_ s x=>z2 λa p=>z5 (λk:Hom _ _=>k.p a.2.1 s (x a p)) h)
  cV
def aR[zI V][zA V][zB V]:ac K V->ac K V:=
 gv dr dq cU el bq
  (λ_ _ h=>Hom.ext λr _ x=>z2 λW6 q=>z5 (λk:Hom _ _=>k.p r W6 (x W6 q)) h)
  (λ_ _ h=>Hom.ext λr _ x=>z2 λa q=>z5 (λk:Hom _ _=>k.p r a.1 (x a q)) h)
  dn
lemma bH[zI V][zA V][zB V]{C D:ac K V}(h:be C D):be (aj C) (aj D):=
 ir e9 e8 bX d8 cj
  (λ_ _=>rfl) (λ_ _=>rfl) (λ_ _=>rfl) (λ_ _=>rfl) cV
  (λ_ hφ _ v=>pi_qimap _ _ _ λW5=>pi_qimap _ _ _ λ_=>hφ W5 v)
  (λ_ hφ _ v=>pi_qimap (ι:=oX V) _ _ _ λa=>pi_qimap _ _ _ λ_=>hφ a.2.1 v) h
lemma k6[zI V][zA V][zB V]{C D:ac K V}(h:be C D):be (aR C) (aR D):=
 ir dr dq cU el bq
  (λ_ _=>rfl) (λ_ _=>rfl) (λ_ _=>rfl) (λ_ _=>rfl) dn
  (λ_ hφ u _=>pi_qimap _ _ _ λW6=>pi_qimap _ _ _ λ_=>hφ u W6)
  (λ_ hφ u _=>pi_qimap (ι:=oX V) _ _ _ λa=>pi_qimap _ _ _ λ_=>hφ u a.1) h
lemma bv[zI V][zA V][zB V](m:ℕ){C D:ac K V}(h:be C D):be (aj^[m] C) (aj^[m] D):=by
 induction m with
 | zero=>exact h
 | succ m ih=>simpa only[y9] using bH ih
lemma gu(F0 F1:QB K V->QB K V)(F0m:∀{X Y},Hom X Y->Hom (F0 X) (F0 Y))(F1m:∀{X Y},Hom X Y->Hom (F1 X) (F1 Y))(δ:∀X,Hom (F1 X) (F0 X))(j:∀{X Y Z}(g:Hom Y Z) (f:Hom X Y),F0m (g.comp f)=(F0m g).comp (F0m f))(c:∀{X Y Z}(g:Hom Y Z) (f:Hom X Y),F1m (g.comp f)=(F1m g).comp (F1m f))(_:∀X,F0m (Hom.id X)=Hom.id (F0 X))(_:∀X,F1m (Hom.id X)=Hom.id (F1 X))(k:∀X Y,F0m (Hom.zero X Y)=Hom.zero (F0 X) (F0 Y))(e:∀X Y,F1m (Hom.zero X Y)=Hom.zero (F1 X) (F1 Y))(hnat:∀{X Y}(f:Hom X Y),(F0m f).comp (δ X)=(δ Y).comp (F1m f))(s:ℤ)(C:ac K V):be (gv F0 F1 F0m F1m δ (λ_ _ h=>by rw[<-j,h,k]) (λ_ _ h=>by rw[<-c,h,e]) hnat (bE s C)) (bE s (gv F0 F1 F0m F1m δ (λ_ _ h=>by rw[<-j,h,k]) (λ_ _ h=>by rw[<-c,h,e]) hnat C)):=by
 have e1 (n:ℤ):n-1-s=n-s-1:=by omega
 have cn:∀{x y}(h:x=y) u v q,(ah (F:=λm=>F1 (C.o m)) h.symm).p u v
   ((ah (F:=λm=>F1 (C.o m)) h).p u v q)=q:=by rintro _ _ rfl _ _ _;rfl
 refine d2 ⟨λn=>mF (gO (.id _) (Hom.zero _ _))
   (gO (Hom.zero _ _) (ah (F:=λm=>F1 (C.o m)) (e1 n))),
  λn=>Hom.ext λu v ⟨a,b⟩=>
   (by
     rintro _ _ _ rfl rfl p q
     dsimp only[ah,Hom.id,Hom.comp,LinearMap.id_apply,LinearMap.comp_apply]
     simp only[t9,t8];rfl:
     ∀(a0 a1 a2:ℤ)(h1:a1=a0-1) (h2:a2=a1-1)
       (p:(F0 (C.o a0)).S u v) (q:(F1 (C.o a1)).S u v),
       (ah (F:=λm=>k4 (F0 (C.o m)) (F1 (C.o (m-1)))) h1.symm).p u v
         ((F0m (C.d a0)).p u v (p+0)+(δ (C.o (a0-1))).p u v
           (0+(ah (F:=λm=>F1 (C.o m)) h1).p u v q),
          (0:(F1 (C.o (a0-1-1))).S u v) + -((F1m (C.d (a0-1))).p u v (0+(ah (F:=λm=>F1 (C.o m)) h1).p u v q)))=
       (((F0m ((ah (F:=C.o) h1.symm).comp (C.d a0))).p u v p +
         (δ (C.o a1)).p u v q)+0,
        (0:(F1 (C.o (a1-1))).S u v) +(ah (F:=λm=>F1 (C.o m)) h2).p u v ((0:(F1 (C.o a2)).S u v) + -((F1m ((ah (F:=C.o) h2.symm).comp (C.d a1))).p u v q))))
     (n-s) (n-1-s) (n-1-1-s) (e1 n) (e1 (n-1)) a b⟩
  λn u v=>nC
   ⟨λx=>(x.1,(ah (F:=λm=>F1 (C.o m)) (e1 n).symm).p u v x.2),
    λ⟨_,b⟩=>zP (t9 _) ((z5 ((ah (F:=λm=>F1 (C.o m)) (e1 n).symm).p u v) (t8 _)).trans (cn (e1 n) u v b)),
    λ⟨_,b⟩=>zP (t9 _) ((t8 _).trans (cn (e1 n).symm u v b))⟩
lemma gl[zI V][zA V][zB V](s:ℤ)(C:ac K V):be (aj (bE s C)) (bE s (aj C)):=
 gu e9 e8 bX d8 cj
  (λ_ _=>rfl) (λ_ _=>rfl) (λ_=>rfl) (λ_=>rfl)
  (λ_ _=>rfl) (λ_ _=>rfl) cV s C
lemma li[zI V][zA V][zB V](s:ℤ)(C:ac K V):be (aR (bE s C)) (bE s (aR C)):=
 gu dr dq cU el bq
  (λ_ _=>rfl) (λ_ _=>rfl) (λ_=>rfl) (λ_=>rfl)
  (λ_ _=>rfl) (λ_ _=>rfl) dn s C
def aD[zI V][zA V][zB V](C:ac K V):ac K V:=aj (aR C)
lemma gJ[zI V][zA V][zB V]{C D:ac K V}(h:be C D):be (aD C) (aD D):=bH (k6 h)
lemma jo[zI V][zA V][zB V](s:ℤ)(C:ac K V):be (aD (bE s C)) (bE s (aD C)):=
by exact .trans _ _ _ (bH (li s C)) (gl s (aR C))
lemma bR{ι:Type}[zI ι]{M:Type 1}{N:Type*}[y0 M][y0 N](ev:M →+ N){E1 E2:ι->Type 1}[∀v,zI (E1 v)][∀v,zI (E2 v)](a:∀v,E1 v->M)(b:∀v,E2 v->M):ev ((∑v,∑e,a v e)-∑v,∑e,b v e)=(∑v,∑e,ev (a v e))-∑v,∑e,ev (b v e):=
 (ev.map_sub ..).trans<|z6 (· - ·)
  ((s6 ev _ _).trans<|zC λ_ _=>s6 ev _ _)
  ((s6 ev _ _).trans<|zC λ_ _=>s6 ev _ _)
lemma jP{ι:Type}[zI ι]{G:Type 1}[y0 G]{E1 E2:ι->Type 1}[∀v,zI (E1 v)][∀v,zI (E2 v)](d:G)(a a':∀v,E1 v->G)(b b':∀v,E2 v->G)(ha:∀v e,a' v e= -a v e)(hb:∀v e,b' v e= -b v e):((0 + -d)+((∑v,∑e,a' v e)-∑v,∑e,b' v e)=0 + -(d+((∑v,∑e,a v e)-∑v,∑e,b v e)))/\ (0 + -(d+((∑v,∑e,a' v e)-∑v,∑e,b' v e))=(0 + -d)+((∑v,∑e,a v e)-∑v,∑e,b v e)):=by simp only[ha,hb,t8,q6];constructor <;> abel
lemma nu{G:Type 1}[y0 G](x y:G)(h:y= -x):(0:G) + -(0 + -y)= -(0 + -(0 + -x)):=
 by simp[h]
def kI[zI V][zA V][zB V](C:ac K V)(n:ℤ):Hom ((aj (aR C)).o n) ((aR (aj C)).o n):=
 ⟨λ_ _=>⟨⟨λ⟨f0,f1⟩=>
   (λW6 q=>(λW5 p=>(f0 W5 p).1 W6 q,λa p=>(f1 a p).1 W6 q),λb q=>(λW5 p=>(f0 W5 p).2 b q,λa p=>-((f1 a p).2 b q))),
   λ_ _=>zP rfl (z2 λ_ _=>zP rfl (z2 λ_ _=>neg_add ..))⟩,
   λc ⟨_,_⟩=>zP rfl (z2 λ_ _=>zP rfl (z2 λ_ _=>(smul_neg c _).symm))⟩,
   λ_ _ _=>rfl,λ_ _ _=>rfl⟩
lemma lj [zI V][zA V]
  [zB V] (C:ac K V) (n:ℤ):
  ((aR (aj C)).d n).comp (kI C n)=(kI C (n-1)).comp ((aj (aR C)).d n):=
 Hom.ext λr s ⟨f0,f1⟩=>
  let g2:(dq ((aj C).o (n-1))).S r s:=
   λb q=>(λW5 p=>(f0 W5 p).2 b q,λa p=>-((f1 a p).2 b q))
  zP (z2 λW6 q=>zP
    (z2 λW5 p=>
     have k:=bR (ι:=V) (mk'
      (λf:((aR C).o (n-1)).S W5 s=>f.1 W6 q) λ_ _=>rfl)
      (λW7 (e:W7⟶W5)=>f1 ⟨W7,W5,e⟩ (e.toPath.comp p))
      (λW8 (e:W5⟶W8)=>((aR C).o (n-1)).L e s (f1 ⟨W5,W8,e⟩ p))
     have j:=bR (ι:=V) (mk'
      (λf:((aj C).o (n-1)).S r W6=>f.1 W5 p) λ_ _=>rfl)
      (λv2 (e:W6⟶v2)=>g2 ⟨W6,v2,e⟩ (q.cons e))
      (λv1 (e:v1⟶W6)=>((aj C).o (n-1)).R e r (g2 ⟨v1,W6,e⟩ q))
     (z6 (· + ·) (rfl:(C.d n).p W5 W6 ((f0 W5 p).1 W6 q)+_=_) j).trans ((add_right_comm ((C.d n).p W5 W6 ((f0 W5 p).1 W6 q)) _ _).trans (z6 (· + ·) rfl (Eq.symm k))))
    (z2 λa p=>
     have c:=bR (ι:=V) (mk'
      (λf:((aj C).o (n-1)).S r W6=>f.2 a p) λ_ _=>rfl)
      (λv2 (e:W6⟶v2)=>g2 ⟨W6,v2,e⟩ (q.cons e))
      (λv1 (e:v1⟶W6)=>((aj C).o (n-1)).R e r (g2 ⟨v1,W6,e⟩ q))
     (z6 (· + ·) (rfl:(0:(C.o (n-1-1)).S a.2.1 W6) +
       -((C.d (n-1)).p a.2.1 W6 ((f1 a p).1 W6 q))=_) c).trans
      (jP (ι:=V) ((C.d (n-1)).p a.2.1 W6 ((f1 a p).1 W6 q))
       (λv2 (e:W6⟶v2)=>(f1 a p).2 ⟨W6,v2,e⟩ (q.cons e))
       (λv2 (e:W6⟶v2)=>-((f1 a p).2 ⟨W6,v2,e⟩ (q.cons e)))
       (λv1 (e:v1⟶W6)=>(C.o (n-1-1)).R e a.2.1 ((f1 a p).2 ⟨v1,W6,e⟩ q))
       (λv1 (e:v1⟶W6)=>(C.o (n-1-1)).R e a.2.1 (-((f1 a p).2 ⟨v1,W6,e⟩ q)))
       (λ_ _=>rfl) λ_ e=>((C.o (n-1-1)).R e a.2.1).map_neg _).1))
   (z2 λb q=>zP
    (z2 λW5 p=>
     have dL2:=bR (ι:=V) (mk'
      (λf:((aR C).o (n-1)).S W5 s=>f.2 b q) λ_ _=>rfl)
      (λW7 (e:W7⟶W5)=>f1 ⟨W7,W5,e⟩ (e.toPath.comp p))
      (λW8 (e:W5⟶W8)=>((aR C).o (n-1)).L e s (f1 ⟨W5,W8,e⟩ p))
     (jP (ι:=V) ((C.d (n-1)).p W5 b.1 ((f0 W5 p).2 b q))
      (λW7 (e:W7⟶W5)=>(f1 ⟨W7,W5,e⟩ (e.toPath.comp p)).2 b q)
      (λW7 (e:W7⟶W5)=>-((f1 ⟨W7,W5,e⟩ (e.toPath.comp p)).2 b q))
      (λW8 (e:W5⟶W8)=>(C.o (n-1-1)).L e b.1 ((f1 ⟨W5,W8,e⟩ p).2 b q))
      (λW8 (e:W5⟶W8)=>(C.o (n-1-1)).L e b.1 (-((f1 ⟨W5,W8,e⟩ p).2 b q)))
      (λ_ _=>rfl) λ_ e=>((C.o (n-1-1)).L e b.1).map_neg _).2.trans
       (z6 (· + ·) rfl dL2.symm))
    (z2 λa p=>nu ((C.d (n-1-1)).p a.2.1 b.1 ((f1 a p).2 b q)) _ (((C.d (n-1-1)).p a.2.1 b.1).map_neg _)))
lemma fz[zI V][zA V][zB V](C:ac K V):be (aj (aR C)) (aR (aj C)):=
 d2 ⟨kI C,lj C⟩
  λ_ _ _=>nC
   ⟨λ⟨g0,g1⟩=>(λW5 p=>(λW6 q=>(g0 W6 q).1 W5 p,λb q=>(g1 b q).1 W5 p),
      λa p=>(λW6 q=>(g0 W6 q).2 a p,λb q=>-((g1 b q).2 a p))),
    λ_=>zP rfl (z2 λ_ _=>zP rfl (z2 λ_ _=>neg_neg _)),
    λ_=>zP rfl (z2 λ_ _=>zP rfl (z2 λ_ _=>neg_neg _))⟩
lemma h7 [zI V][zA V]
  [zB V] (m:ℕ) (C:ac K V):
  be (aD^[m] C) (aj^[m] (aR^[m] C)):=by
 have hcomm:∀k (D:ac K V),
   be (aR (aj^[k] D)) (aj^[k] (aR D)):=λk=>by
  induction k with
  | zero=>exact λD=>oF _
  | succ k ih=>
   intro D;simp only[y9]
   exact oC _ _ _
    (oE _ _ (fz ((aj^[k]) D))) (bH (ih D))
 induction m with
 | zero=>exact oF _
 | succ m ih=>
  simp only[y9]
  exact oC _ _ _ (gJ ih) (bH (hcomm m _))
lemma cO [zI V][zA V]
  [zB V] (X:QB K V):
  (∀k:Fin 3,zN (d0 (ap (aD (a9 0 X)) k.1) (bY X k)))/\
  (∀n:ℤ,n≠0->n≠1->n≠2->ay (ap (aD (a9 0 X)) n)):=by
 let C:=aD (a9 0 X)
 have z0:∀{n:ℤ},n≠0->∀{u v}(x:((a9 0 X).o n).S u v),x=0:=
  λ{n} hn {u v} x=>(ck 0 n hn X u v).elim x 0
 let mkI {A B:QB K V} (f:Hom A B) (g:∀u v,B.S u v->A.S u v)
    (l:∀u v x,g u v (f.p u v x)=x) (r:∀u v y,f.p u v (g u v y)=y):d0 A B:=
  cX f λu v=>nC ⟨g u v,l u v,r u v⟩
 let e0:d0 (C.o 0) (mG X):=mkI
  ⟨λ_ _=>⟨⟨λx W5 p=>(x.1 W5 p).1,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_ _ _=>rfl,λ_ _ _=>rfl⟩
  (λ_ _ y=>(λW5 p=>(y W5 p,0),0))
  (λ_ _ _=>zP (z2 λ_ _=>
    zP rfl (z2 λ_ _=>(z0 (by omega) _).symm))
    (z2 λ_ _=>zP
     (z2 λ_ _=>(z0 (by omega) _).symm)
     (z2 λ_ _=>(z0 (by omega) _).symm))) λ_ _ _=>rfl
 let e1:d0 (C.o 1) (k7 X):=mkI
  ⟨λ_ _=>⟨⟨λx=>(λa p=>(x.2 a p).1,λW5 p=>(x.1 W5 p).2),λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_ _ _=>rfl,λ_ _ _=>rfl⟩
  (λ_ _ y=>(λW5 p=>(0,y.2 W5 p),λa p=>(y.1 a p,0)))
  (λ_ _ _=>zP (z2 λ_ _=>
    zP (z2 λ_ _=>(z0 (by omega) _).symm) rfl)
    (z2 λ_ _=>zP rfl
     (z2 λ_ _=>(z0 (by omega) _).symm))) λ_ _ _=>rfl
 let e2:d0 (C.o 2) (kK X):=mkI
  ⟨λ_ _=>⟨⟨λx a p=>-(x.2 a p).2,
     λ_ _=>z2 λ_ _=>neg_add ..⟩,
    λ_ _=>z2 λ_ _=>(smul_neg ..).symm⟩,
    λ_ _ _=>rfl,λ_ _ _=>rfl⟩
  (λ_ _ y=>(0,λa p=>(0,-y a p)))
  (λ_ _ _=>zP (z2 λ_ _=>zP
     (z2 λ_ _=>(z0 (by omega) _).symm)
     (z2 λ_ _=>(z0 (by omega) _).symm))
    (z2 λ_ _=>zP
     (z2 λ_ _=>(z0 (by omega) _).symm)
     (z2 λ_ _=>neg_neg _)))
  λ_ _ _=>z2 λ_ _=>neg_neg _
 have zC:∀{n:ℤ},n≠0->n≠1->n≠2->∀u v (x:(C.o n).S u v),x=0:=
  λh0 _ _ _ _ _=>zP (z2 λ_ _=>zP
     (z2 λ_ _=>z0 h0 _)
     (z2 λ_ _=>z0 (by omega) _))
    (z2 λ_ _=>zP
     (z2 λ_ _=>z0 (by omega) _)
     (z2 λ_ _=>z0 (by omega) _))
 have c:∀u v x,e0.hom.p u v ((aZ C 0).p u v x)=
    (gn X).p u v (e1.hom.p u v x):=λu v (x:(C.o 1).S u v)=>
  z4 λW5 p W6 q=>
    (z6 (· + ·) (t8 _)
     ((bR (ι:=V) (mk' (λf:((aR (a9 0 X)).o 0).S W5 v=>
      f.1 W6 q) λ_ _=>rfl) _ _).trans
       (bR (ι:=V) (mk' (λf:(dr X).S W5 v=>f W6 q) λ_ _=>rfl) _ _).symm)).trans (add_comm _ _)
 have hd2:∀u v x,e1.hom.p u v ((C.d 2).p u v x)=
    (gI X).p u v (e2.hom.p u v x):=λu v x=>
  zP (z4 λa p W6 q=>
     ((jP (ι:=V) (0:X.S a.2.1 W6)
      (λv2 (e:W6⟶v2)=>(x.2 a p).2 ⟨W6,v2,e⟩ (q.cons e))
      (λv2 (e:W6⟶v2)=>-((x.2 a p).2 ⟨W6,v2,e⟩ (q.cons e)))
      (λv1 (e:v1⟶W6)=>X.R e a.2.1 ((x.2 a p).2 ⟨v1,W6,e⟩ q))
      (λv1 (e:v1⟶W6)=>X.R e a.2.1 (-((x.2 a p).2 ⟨v1,W6,e⟩ q)))
      (λ_ _=>rfl) λ_ _=>(X.R _ a.2.1).map_neg _).1.symm.trans
       ((z5 (· + _) ((t8 _).trans neg_zero)).trans (t8 _))))
    (z4 λW5 p b q=>
     have j:=bR (ι:=V) (mk'
      (λf:((aR (a9 0 X)).o 1).S W5 v=>(f.2 b q:X.S W5 b.1))
      λ_ _=>rfl)
      (λW7 (e:W7⟶W5)=>x.2 ⟨W7,W5,e⟩ (e.toPath.comp p))
      (λW8 (e:W5⟶W8)=>((aR (a9 0 X)).o 1).L e v (x.2 ⟨W5,W8,e⟩ p))
     have hL2:=z5 Neg.neg<|bR (ι:=V) (mk'
      (λf:(dq X).S W5 v=>f b q) λ_ _=>rfl)
      (λW7 (e:W7⟶W5)=>(e2.hom.p u v x) ⟨W7,W5,e⟩ (e.toPath.comp p))
      (λW8 (e:W5⟶W8)=>(dq X).L e v ((e2.hom.p u v x) ⟨W5,W8,e⟩ p))
     (z6 (HAdd.hAdd (α:=X.S W5 b.1) (β:=X.S W5 b.1)) rfl j).trans<|
      (jP (ι:=V) (G:=X.S W5 b.1) 0
       (λW7 (e:W7⟶W5)=>(x.2 ⟨W7,W5,e⟩ (e.toPath.comp p)).2 b q)
       (λW7 (e:W7⟶W5)=>-((x.2 ⟨W7,W5,e⟩ (e.toPath.comp p)).2 b q))
       (λW8 (e:W5⟶W8)=>X.L e b.1 ((x.2 ⟨W5,W8,e⟩ p).2 b q))
       (λW8 (e:W5⟶W8)=>X.L e b.1 (-((x.2 ⟨W5,W8,e⟩ p).2 b q)))
       (λ_ _=>rfl) λ_ _=>(X.L _ b.1).map_neg _).2.symm.trans<|
      (t8 _).trans<|(z5 Neg.neg (t8 _)).trans hL2.symm)
 let ckI {A1 B1 A2 B2:QB K V} (f1:Hom A1 B1) (f2:Hom A2 B2) (eA:d0 A1 A2)
    (eB:d0 B1 B2) (hc:∀u v a,eB.hom.p u v (f1.p u v a)=f2.p u v (eA.hom.p u v a)):
    d0 (cB f1) (cB f2):=mkI
  ⟨λu v=>mapQ _ _ (eB.hom.p u v) λ_ h=>
     let⟨a,ha⟩:=nv h
     nw ⟨eA.hom.p u v a,(hc u v a).symm.trans (z5 _ ha)⟩,
   λe v=>nZ λx=>z5 Submodule.Quotient.mk (eB.hom.J e v x),
   λe u=>nZ λx=>z5 Submodule.Quotient.mk (eB.hom.G e u x)⟩
  (λu v=>mapQ _ _ (eB.inv.p u v) λ_ h=>
    let⟨a,ha⟩:=nv h
    nw ⟨eA.inv.p u v a,
     by rw[<-ha,<-eA.right_inv u v a,<-hc,eB.left_inv,eA.left_inv]⟩)
  (λu v=>nZ λx=>z5 Submodule.Quotient.mk (eB.left_inv u v x))
  (λu v=>nZ λx=>z5 Submodule.Quotient.mk (eB.right_inv u v x))
 let krI {A1 B1 A2 B2:QB K V} (f1:Hom A1 B1) (f2:Hom A2 B2) (eA:d0 A1 A2)
    (eB:d0 B1 B2) (hc:∀u v a,eB.hom.p u v (f1.p u v a)=f2.p u v (eA.hom.p u v a)):
    d0 (lV f1) (lV f2):=mkI
  ⟨λu v=>((eA.hom.p u v).domRestrict _).codRestrict _ λx=>
     ny (by
      change f2.p u v (eA.hom.p u v x.1)=0;rw[<-hc,nx x.2,t5]),
   λe v x=>oq (eA.hom.J e v x.1),
   λe u x=>oq (eA.hom.G e u x.1)⟩
  (λu v y=>⟨eA.inv.p u v y.1,ny (by
    rw[<-eB.left_inv u v (f1.p u v (eA.inv.p u v y.1)),hc,eA.right_inv,nx y.2,t5])⟩)
  (λu v x=>oq (eA.left_inv u v x.1)) (λu v y=>oq (eA.right_inv u v y.1))
 exact⟨fun
    | ⟨0,_⟩=>
      ⟨ckI _ _ e1 (mkI ⟨λu v=>(e0.hom.p u v).comp (Submodule.subtype _),
      λe v x=>e0.hom.J e v x.1,λe u x=>e0.hom.G e u x.1⟩
      (λu v y=>⟨e0.inv.p u v y,ny
       (zC (n:=0-1) (by omega) (by omega) (by omega) u v _)⟩)
      (λu v x=>oq (e0.left_inv u v x.1)) e0.right_inv) c⟩
    | ⟨1,_⟩=>⟨ckI _ _ e2 (krI _ _ e1 e0 c) λu v x=>oq (hd2 u v x)⟩
    | ⟨2,_⟩=>⟨(ckI _ (Hom.zero _ _) (d0.refl _) (krI _ _ e2 e1 hd2) λu v a=>
       oq<|by
        rw[zC (n:=2+1) (by omega) (by omega) (by omega) u v a,t5,t5]
        rfl).trans<|
      mkI ⟨λ_ _=>liftQ _ .id λ_ h=>by
        obtain⟨a,rfl⟩:=nv h;exact ny rfl,
       λ_ _=>nZ λ_=>rfl,
       λ_ _=>nZ λ_=>rfl⟩
       (λ_ _=>Submodule.Quotient.mk) (λ_ _=>nZ λ_=>rfl)
       λ_ _ _=>rfl⟩,
  λn h0 h1 h2 u v=>⟨nZ λx=>nZ λy=>z5 Submodule.Quotient.mk<|oq<|(zC h0 h1 h2 u v x.1).trans (zC h0 h1 h2 u v y.1).symm⟩⟩
lemma gZ[zI V][zA V][zB V](X:QB K V)(k:Fin 3)(hpure:∀j:Fin 3,j≠k->ay (bY X j)):be (aD (a9 0 X)) (a9 k.1 (bY X k)):=by
 have⟨hH,c⟩:=cO X
 refine oC _ _ _ (cN _ k.1 λn hn=>?_)
  (bi k.1 (hH k).some)
 by_cases h0:n=0
 · subst h0;exact(bl (hH 0).some).mpr (hpure 0 λh=>by subst h;exact hn rfl)
 ·
  by_cases h1:n=1
  ·
   subst h1;exact(bl (hH 1).some).mpr
    (hpure 1 λh=>by subst h;exact hn rfl)
  ·
   by_cases h2:n=2
   ·
    subst h2;exact(bl (hH 2).some).mpr
     (hpure 2 λh=>by subst h;exact hn rfl)
   · exact c n h0 h1 h2
def f6 (C:ac K V):ac K (OppV V) where
 o n:=gU (C.o n)
 d n:=lP (C.d n)
 dd n:=Hom.ext λa b x=>z5 (λg:Hom _ _=>g.p b.val a.val x) (C.dd n)
lemma m6{C D:ac K V}(h:be C D):be (f6 C) (f6 D):=by
 induction h with
 | rel A B hr=>
  obtain⟨φ,hφ⟩:=hr
  exact oD _ _ ⟨⟨λn=>lP (φ.f n),
   λn=>Hom.ext λa b x=>z5 (λg:Hom _ _=>g.p b.val a.val x) (φ.C n)⟩,
   λa b=>hφ b.val a.val⟩
 | refl _=>exact oF _
 | symm _ _ _ ih=>exact oE _ _ ih
 | trans _ _ _ _ _ ih1 ih2=>exact oC _ _ _ ih1 ih2
lemma swapCB_qeqB_iff {C D:ac K V}:be (f6 C) (f6 D)↔be C D:=by
 refine⟨λh=>?_,m6⟩
 let unsw (E:ac K (OppV V)):ac K V:=
  {o:=λn=>{S:=λu v=>(E.o n).S ⟨v⟩ ⟨u⟩,A:=λ_ _=>zJ,M:=λ_ _=>zJ,L:=λe v=>(E.o n).R e ⟨v⟩,R:=λe u=>(E.o n).L e ⟨u⟩,C:=λe1 e2 x=>((E.o n).C e2 e1 x).symm},d:=λn=>{p:=λu v=>(E.d n).p ⟨v⟩ ⟨u⟩,J:=λe v=>(E.d n).G e ⟨v⟩,G:=λe u=>(E.d n).J e ⟨u⟩},dd:=λn=>Hom.ext λu v x=>z5 (λg:Hom _ _=>g.p ⟨v⟩ ⟨u⟩ x) (E.dd n)}
 have hun:∀{A B:ac K (OppV V)},be A B->be (unsw A) (unsw B):=λhr=>by
  induction hr with
  | rel A B h0=>
   obtain⟨φ,hφ⟩:=h0
   exact oD _ _ ⟨⟨λn=>⟨λu v=>(φ.f n).p ⟨v⟩ ⟨u⟩,
    λe v=>(φ.f n).G e ⟨v⟩,λe u=>(φ.f n).J e ⟨u⟩⟩,
    λn=>Hom.ext λu v x=>z5 (λg:Hom _ _=>g.p ⟨v⟩ ⟨u⟩ x) (φ.C n)⟩,
    λu v=>hφ ⟨v⟩ ⟨u⟩⟩
  | refl _=>exact oF _
  | symm _ _ _ ih=>exact oE _ _ ih
  | trans _ _ _ _ _ ih1 ih2=>exact oC _ _ _ ih1 ih2
 have eqC:∀E:ac K V,be E (unsw (f6 E)):=λE=>
  d2 ⟨λ_=>Hom.id _,λ_=>rfl⟩ λ_ _ _=>oi
 exact .trans _ _ _ (eqC C) (.trans _ _ _ (hun h) (.symm _ _ (eqC D)))
lemma gj[zI V][zA V][zB V](C:ac K V):be (f6 (aR C)) (aj (f6 C)):=
 d2 ⟨λ_=>⟨λ_ _=>⟨⟨λ⟨f0,f1⟩=>
   (λW5 p=>f0 W5.val (a7 p),λar p=>f1 ⟨ar.2.1.val,ar.1.val,ar.2.2⟩ (a7 p)),
   λ_ _=>rfl⟩,λ_ _=>rfl⟩,
  λe _ ⟨f0,f1⟩=>zP
   (z2 λW5 p=>z5 (f0 W5.val) (by rw[a7]))
   (z2 λar p=>z5 (f1 ⟨ar.2.1.val,ar.1.val,ar.2.2⟩) (by rw[a7])),
  λ_ _ ⟨_,_⟩=>rfl⟩,
  λn=>Hom.ext λa b ⟨f0,f1⟩=>zP
   (z2 λW5 p=>
     z5 (((C.d n).p b.val W5.val (f0 W5.val (a7 p))) + ·)
       (z6 (· - ·)
        ((o3 (dy V) λw:OppV V=>
         ∑e:w⟶W5,f1 ⟨W5.val,w.val,e⟩ (a7 ((Quiver.Hom.toPath (V:=OppV V) e).comp p))).symm.trans<|
         zC λ(W7:V) _=>zC λ(e:(⟨W7⟩:OppV V)⟶W5) _=>
          z5 (f1 ⟨W5.val,W7,e⟩) ((dk _ p).trans<|
           (z5 ((a7 p).comp ·) (by
            change a7 (Path.nil.cons e)=_
            rw[a7,a7,Path.comp_nil])).trans
             (q5 (V:=V) (a7 p) e)))
        (o3 (dy V) λw:OppV V=>∑e:W5⟶w,(C.o (n-1)).R e b.val (f1 ⟨w.val,W5.val,e⟩ (a7 p))).symm))
   rfl⟩
  λ_ _ _=>nC
   ⟨λ⟨g0,g1⟩=>(λW6 q=>g0 ⟨W6⟩ (al q),
     λar q=>g1 ⟨⟨ar.2.1⟩,⟨ar.1⟩,ar.2.2⟩ (al q)),
    λ⟨_,_⟩=>zP (z2 λ_ q=>z5 _ (ae q)) (z2 λ_ q=>z5 _ (ae q)),
    λ⟨_,_⟩=>zP (z1 λ⟨_⟩=>z1 λp=>z5 _ (aA p)) (z1 λ⟨⟨_⟩,⟨_⟩,_⟩=>z1 λp=>z5 _ (aA p))⟩
def j5 (Y X:QB K V):QB K V where
 S u v:=∀W5:V,(X.S W5 v→ₗ[K]K)→ₗ[K]Y.S u W5
 A _ _:=zJ
 M _ _:=zJ
 L e _:=
  {toFun:=λf W5=>(Y.L e W5).comp (f W5)
   map_add':=λf g=>z1 λW5=>nM λx=>
    (Y.L e W5).map_add (f W5 x) (g W5 x)
   map_smul':=λc f=>z1 λW5=>nM λx=>
    (Y.L e W5).map_smul c (f W5 x)}
 R e _:=
  {toFun:=λf W5=>(f W5).comp (LinearMap.lcomp K K (X.R e W5))
   map_add':=λ_ _=>rfl,map_smul':=λ_ _=>rfl}
 C _ _ _:=rfl
def kC (Y X:QB K V):QB K V where
 S u v:=∀a:oX V,(X.S a.2.1 v→ₗ[K]K)→ₗ[K]Y.S u a.1
 A _ _:=zJ
 M _ _:=zJ
 L e _:=
  {toFun:=λf a=>(Y.L e a.1).comp (f a)
   map_add':=λf g=>z1 λa=>nM λx=>
    (Y.L e a.1).map_add (f a x) (g a x)
   map_smul':=λc f=>z1 λa=>nM λx=>
    (Y.L e a.1).map_smul c (f a x)}
 R e _:=
  {toFun:=λf a=>(f a).comp (LinearMap.lcomp K K (X.R e a.2.1))
   map_add':=λ_ _=>rfl,map_smul':=λ_ _=>rfl}
 C _ _ _:=rfl
def iB (X:QB K V) {Y1 Y2:QB K V} (φ:Hom Y1 Y2):
  Hom (j5 Y1 X) (j5 Y2 X) where
 p u _:=
  {toFun:=λf W5=>(φ.p u W5).comp (f W5)
   map_add':=λf g=>z1 λW5=>nM λx=>
    (φ.p u W5).map_add (f W5 x) (g W5 x)
   map_smul':=λc f=>z1 λW5=>nM λx=>
    (φ.p u W5).map_smul c (f W5 x)}
 J e _ f:=z1 λW5=>nM λα=>φ.J e W5 (f W5 α)
 G _ _ _:=rfl
def gC (X:QB K V) {Y1 Y2:QB K V} (φ:Hom Y1 Y2):
  Hom (kC Y1 X) (kC Y2 X) where
 p u _:=
  {toFun:=λf a=>(φ.p u a.1).comp (f a)
   map_add':=λf g=>z1 λa=>nM λx=>
    (φ.p u a.1).map_add (f a x) (g a x)
   map_smul':=λc f=>z1 λa=>nM λx=>
    (φ.p u a.1).map_smul c (f a x)}
 J e _ f:=z1 λa=>nM λα=>φ.J e a.1 (f a α)
 G _ _ _:=rfl
def j4 [zI V][zA V] (X Y:QB K V):
   Hom (kC Y X) (j5 Y X):=
 let F (u v:V) (g:(kC Y X).S u v) (W5:V) (α:X.S W5 v→ₗ[K]K):Y.S u W5:=
   (∑W7,∑e:W7⟶W5,Y.R e u (g ⟨W7,W5,e⟩ α)) - ∑W8,∑e:W5⟶W8,(g ⟨W5,W8,e⟩ (α.comp (X.L e v)):Y.S u W5)
 ⟨λu v=>⟨⟨λg W5=>⟨⟨F u v g W5,λα β=>by
       dsimp only[F];simp only[map_add,LinearMap.add_comp,Finset.sum_add_distrib,sub_add_sub_comm]⟩,
       λc α=>by
         dsimp only[F];simp only[map_smul,LinearMap.smul_comp,RingHom.id_apply,Finset.smul_sum,smul_sub]⟩,
     λa b=>z1 λW5=>nM λα=>
       (z6 (· - ·)
         ((zC λ_ _=>(zC λ_ _=>(Y.R _ u).map_add _ _).trans o1).trans o1)
         ((zC λ_ _=>o1).trans o1)).trans (sub_add_sub_comm _ _ _ _).symm⟩,
     λc a=>z1 λW5=>nM λα=>
       (z6 (· - ·)
         ((zC λ_ _=>(zC λ_ _=>(Y.R _ u).map_smul c _).trans Finset.smul_sum.symm).trans Finset.smul_sum.symm)
         ((zC λ_ _=>Finset.smul_sum.symm).trans Finset.smul_sum.symm)).trans (smul_sub c _ _).symm⟩,
  λe _ g=>z1 λW5=>nM λα=>
    (((Y.L e W5).map_sub _ _).trans<|z6 (· - ·)
      ((s6 (Y.L e W5) _ _).trans<|zC λW7 _=>(s6 (Y.L e W5) _ _).trans<|zC λe' _=>Y.C e e' (g ⟨W7,W5,e'⟩ α))
      ((s6 (Y.L e W5) _ _).trans<|zC λ_ _=>s6 (Y.L e W5) _ _)).symm,
  λc u g=>z1 λW5=>nM λα=>
    z5 ((∑W7,∑e:W7⟶W5,Y.R e u (g ⟨W7,W5,e⟩ (α.comp (X.R c W5)))) - ·)<|
    zC λ_ _=>zC λe _=>z5 (g _) (nM λx=>z5 α (X.C e c x))⟩
lemma ft[zI V][zA V](X Y:QB K V)(u v:V)(g:(kC Y X).S u v)(W5:V)(α:X.S W5 v→ₗ[K]K):(j4 X Y).p u v g W5 α=(∑W7,∑e:W7⟶W5,Y.R e u (g ⟨W7,W5,e⟩ α)) -(∑W8,∑e:W5⟶W8,g ⟨W5,W8,e⟩ (α.comp (X.L e v))):=by dsimp only[j4];rfl
lemma fd [zI V][zA V] (X:QB K V)
  {Y1 Y2:QB K V} (φ:Hom Y1 Y2):
  Hom.comp (iB X φ) (j4 X Y1)=Hom.comp (j4 X Y2) (gC X φ):=
 Hom.ext λu v g=>z1 λW5=>nM λα=>by
  have hL:(Hom.comp (iB X φ) (j4 X Y1)).p u v g W5 α=
   φ.p u W5 ((j4 X Y1).p u v g W5 α):=rfl
  have hR:(Hom.comp (j4 X Y2) (gC X φ)).p u v g W5 α=
   (j4 X Y2).p u v ((gC X φ).p u v g) W5 α:=rfl
  rw[hL,hR,ft,ft]
  simp only[r4,s6,φ.G];rfl
def bK[zI V][zA V](X:QB K V):ac K V->ac K V:=
 gv (λY=>j5 Y X) (λY=>kC Y X) (iB X) (gC X) (j4 X)
  (λ_ _ h=>Hom.ext λu _ x=>z1 λW5=>nM λα=>z5 (λk:Hom _ _=>k.p u W5 (x W5 α)) h)
  (λ_ _ h=>Hom.ext λu _ x=>z1 λa=>nM λα=>z5 (λk:Hom _ _=>k.p u a.1 (x a α)) h)
  (fd X)
lemma la[zI V][zA V](X:QB K V){C D:ac K V}(h:be C D):be (bK X C) (bK X D):=
 ir (λY=>j5 Y X) (λY=>kC Y X) (iB X) (gC X) (j4 X)
  (λ_ _=>rfl) (λ_ _=>rfl) (λ_ _=>rfl) (λ_ _=>rfl) (fd X)
  (λ_ hφ u _=>pi_qimap _ _ _ λW5=>lw _ _ _ (hφ u W5))
  (λ_ hφ u _=>pi_qimap (ι:=oX V) _ _ _ λa=>lw _ _ _ (hφ u a.1)) h
lemma kj[zI V][zA V](X:QB K V)(s:ℤ)(C:ac K V):be (bK X (bE s C)) (bE s (bK X C)):=
 gu (λY=>j5 Y X) (λY=>kC Y X) (iB X) (gC X) (j4 X)
  (λ_ _=>rfl) (λ_ _=>rfl) (λ_=>rfl) (λ_=>rfl)
  (λ_ _=>rfl) (λ_ _=>rfl) (fd X) s C
def jm[zI V][zA V][zB V](X:QB K V)(C:ac K V)(n:ℤ):Hom ((aj (bK X C)).o n) ((bK X (aj C)).o n):=
 ⟨λ_ _=>⟨⟨λ⟨f0,f1⟩=>
   (λw=>(LinearMap.pi λW5=>LinearMap.pi λp=>(f0 W5 p).1 w).prod
      (LinearMap.pi λa=>LinearMap.pi λp=>(f1 a p).1 w),
    λb=>(LinearMap.pi λW5=>LinearMap.pi λp=>(f0 W5 p).2 b).prod (LinearMap.pi λa=>LinearMap.pi λp=>-((f1 a p).2 b))),
   λ⟨_,_⟩ ⟨_,_⟩=>zP rfl (z1 λ_=>nM λ_=>zP rfl (z2 λ_ _=>neg_add ..))⟩,
   λc ⟨_,_⟩=>zP rfl (z1 λ_=>nM λ_=>zP rfl (z2 λ_ _=>(smul_neg c _).symm))⟩,
   λ_ _ _=>rfl,λ_ _ _=>rfl⟩
lemma lh [zI V][zA V]
  [zB V] (X:QB K V) (C:ac K V) (n:ℤ):
  ((bK X (aj C)).d n).comp (jm X C n)=(jm X C (n-1)).comp ((aj (bK X C)).d n):=
 Hom.ext λr v ⟨f0,f1⟩=>
  let g2:=((jm X C n).p r v (f0,f1)).2
  zP (z1 λw=>nM λα=>zP
    (z2 λW5 p=>
     have k:=bR (ι:=V) (mk'
      (λf:((bK X C).o (n-1)).S W5 v=>f.1 w α) λ_ _=>rfl)
      (λW7 (e:W7⟶W5)=>f1 ⟨W7,W5,e⟩ (e.toPath.comp p))
      (λW8 (e:W5⟶W8)=>((bK X C).o (n-1)).L e v (f1 ⟨W5,W8,e⟩ p))
     have j:=(z5 (λz:((aj C).o (n-1)).S r w=>z.1 W5 p)
      (ft X ((aj C).o (n-1)) r v g2 w α)).trans<|
      bR (ι:=V) (mk'
       (λf:((aj C).o (n-1)).S r w=>f.1 W5 p) λ_ _=>rfl)
       (λw1 (e:w1⟶w)=>((aj C).o (n-1)).R e r (g2 ⟨w1,w,e⟩ α))
       (λw2 (e:w⟶w2)=>g2 ⟨w,w2,e⟩ (α.comp (X.L e v)))
     (z6 (· + ·) (rfl:(C.d n).p W5 w ((f0 W5 p).1 w α)+_=_) j).trans ((add_right_comm ((C.d n).p W5 w ((f0 W5 p).1 w α)) _ _).trans (z6 (· + ·) rfl (Eq.symm k))))
    (z2 λa p=>
     have c:=(z5 (λz:((aj C).o (n-1)).S r w=>z.2 a p)
      (ft X ((aj C).o (n-1)) r v g2 w α)).trans<|
      bR (ι:=V) (mk'
       (λf:((aj C).o (n-1)).S r w=>f.2 a p) λ_ _=>rfl)
       (λw1 (e:w1⟶w)=>((aj C).o (n-1)).R e r (g2 ⟨w1,w,e⟩ α))
       (λw2 (e:w⟶w2)=>g2 ⟨w,w2,e⟩ (α.comp (X.L e v)))
     (z6 (· + ·) (rfl:(0:(C.o (n-1-1)).S a.2.1 w) +
       -((C.d (n-1)).p a.2.1 w ((f1 a p).1 w α))=_) c).trans
      (jP (ι:=V) ((C.d (n-1)).p a.2.1 w ((f1 a p).1 w α))
       (λw1 (e:w1⟶w)=>(C.o (n-1-1)).R e a.2.1 ((f1 a p).2 ⟨w1,w,e⟩ α))
       (λw1 (e:w1⟶w)=>(C.o (n-1-1)).R e a.2.1 (-((f1 a p).2 ⟨w1,w,e⟩ α)))
       (λw2 (e:w⟶w2)=>(f1 a p).2 ⟨w,w2,e⟩ (α.comp (X.L e v)))
       (λw2 (e:w⟶w2)=>-((f1 a p).2 ⟨w,w2,e⟩ (α.comp (X.L e v))))
       (λ_ e=>((C.o (n-1-1)).R e a.2.1).map_neg _) λ_ _=>rfl).1))
   (z1 λb=>nM λα=>zP
    (z2 λW5 p=>
     have dL2:=bR (ι:=V) (mk'
      (λf:((bK X C).o (n-1)).S W5 v=>f.2 b α) λ_ _=>rfl)
      (λW7 (e:W7⟶W5)=>f1 ⟨W7,W5,e⟩ (e.toPath.comp p))
      (λW8 (e:W5⟶W8)=>((bK X C).o (n-1)).L e v (f1 ⟨W5,W8,e⟩ p))
     (jP (ι:=V) ((C.d (n-1)).p W5 b.1 ((f0 W5 p).2 b α))
      (λW7 (e:W7⟶W5)=>(f1 ⟨W7,W5,e⟩ (e.toPath.comp p)).2 b α)
      (λW7 (e:W7⟶W5)=>-((f1 ⟨W7,W5,e⟩ (e.toPath.comp p)).2 b α))
      (λW8 (e:W5⟶W8)=>(C.o (n-1-1)).L e b.1 ((f1 ⟨W5,W8,e⟩ p).2 b α))
      (λW8 (e:W5⟶W8)=>(C.o (n-1-1)).L e b.1 (-((f1 ⟨W5,W8,e⟩ p).2 b α)))
      (λ_ _=>rfl) λ_ e=>((C.o (n-1-1)).L e b.1).map_neg _).2.trans
       (z6 (· + ·) rfl dL2.symm))
    (z2 λa p=>nu ((C.d (n-1-1)).p a.2.1 b.1 ((f1 a p).2 b α)) _ (((C.d (n-1-1)).p a.2.1 b.1).map_neg _)))
lemma ij[zI V][zA V][zB V](X:QB K V)(C:ac K V):be (aj (bK X C)) (bK X (aj C)):=
 d2 ⟨jm X C,lh X C⟩
  λ_ _ _=>nC
   ⟨λ⟨g0,g1⟩=>
     (λW5 p=>(λw=>(LinearMap.proj p).comp ((LinearMap.proj W5).comp ((LinearMap.fst K _ _).comp (g0 w))),
        λb=>(LinearMap.proj p).comp ((LinearMap.proj W5).comp ((LinearMap.fst K _ _).comp (g1 b)))),
      λa p=>(λw=>(LinearMap.proj p).comp ((LinearMap.proj a).comp ((LinearMap.snd K _ _).comp (g0 w))),λb=>-((LinearMap.proj p).comp ((LinearMap.proj a).comp ((LinearMap.snd K _ _).comp (g1 b)))))),
    λ_=>zP rfl (z2 λ_ _=>zP rfl (z1 λ_=>nM λ_=>neg_neg _)),
    λ_=>zP rfl (z1 λ_=>nM λ_=>zP rfl (z2 λ_ _=>neg_neg _))⟩
lemma fb (F0 F1:QB K V->QB K V)
  (F0m:∀{X Y},Hom X Y->Hom (F0 X) (F0 Y)) (F1m:∀{X Y},Hom X Y->Hom (F1 X) (F1 Y))
  (δ:∀X,Hom (F1 X) (F0 X)) (h0z h1z hnat)
  (e:ay (F0 (dM (K:=K) (V:=V)))) (c:ay (F1 (dM (K:=K) (V:=V))))
  (Y Z:QB K V) (ε:Hom (F0 Y) Z) (hex:∀u v,l8 ((δ Y).p u v) (ε.p u v)):
  be (gv F0 F1 F0m F1m δ h0z h1z hnat (a9 0 Y)) (a9 0 Z):=by
 let S:=a9 0 Y;let G:=gv F0 F1 F0m F1m δ h0z h1z hnat S
 have s0:∀{n},n≠0->∀u v,Subsingleton ((F0 (S.o n)).S u v):=
  λhn u v=>by dsimp[S,a9];rw[if_neg hn];exact e u v
 have s1:∀{n},n≠0->∀u v,Subsingleton ((F1 (S.o n)).S u v):=
  λhn u v=>by dsimp[S,a9];rw[if_neg hn];exact c u v
 let p1:Hom (G.o 0) (F0 Y):=
  ⟨λ_ _=>⟨⟨Prod.fst,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_ _ _=>rfl,λ_ _ _=>rfl⟩
 refine .rel _ _ ⟨⟨λn=>if hn:n=0 then (ah (F:=(a9 0 Z).o) hn.symm).comp
   ((ε.comp p1).comp (ah (F:=G.o) hn)) else Hom.zero _ _,
  λn=>Hom.ext λu v x=>by
   by_cases h1:n-1=0
   ·
    obtain rfl:n=1:=by omega
    simp only[s8 h1,iC,Hom.comp,x9,Hom.zero,LinearMap.zero_apply]
    have hx:(F0m (S.d 1)).p u v x.1=0:=by rw[(s0 (by omega) u v).elim x.1 0,t5]
    have h0:∀m (hm:m=0) (b:(F1 (S.o m)).S u v),
       ε.p u v (p1.p u v ((ah (F:=G.o) hm).p u v (0+(δ _).p u v b,(0:(F1 _).S u v) + -((F1m (S.d m)).p u v b))))=0:=
     by rintro _ rfl b;rw[t8];exact(hex u v).2.2.1 b
    symm;change (ah (F:=(a9 0 Z).o) h1.symm).p u v
     (ε.p u v (p1.p u v ((ah (F:=G.o) h1).p u v ((F0m (S.d 1)).p u v x.1+(δ (S.o (1-1))).p u v x.2,(0:(F1 _).S u v) + -((F1m (S.d (1-1))).p u v x.2)))))=0
    rw[hx,h0 (1-1) h1 x.2];exact t5 _
   · simp[iC,s9 h1];rfl⟩,λu v n=>by
  by_cases hn:n=0
  ·
   subst hn;exact⟨λ⟨a,_⟩ _ ⟨_,hz⟩=>
    let⟨w,hw⟩:=(hex u v).2.2.2 a (hz.trans (t5 _))
    ⟨(0,w),zP (hw.symm.trans (by
       change (δ Y).p u v w=(F0m (S.d 1)).p u v 0+(δ (S.o (1-1))).p u v w
       rw[t5,t8];rfl))
     ((s1 (by omega) u v).elim ..)⟩,
    λz _=>let⟨a,ha⟩:=(hex u v).2.1 z
     ⟨(a,0),zP ((s0 (by omega) u v).elim ..) ((s1 (by omega) u v).elim ..),
      0,ha▸(sub_self (ε.p u v a)).trans (t5 _).symm⟩⟩
  ·
   have:=ck 0 n hn Z u v
   exact⟨λ⟨a,b⟩ h _=>if h1:n=1 then by
     subst h1;refine⟨0,zP ((s0 (by omega) u v).elim ..)
       (((hex u v).1 ?_).trans (t5 _).symm)⟩
     have h':(F0m _).p u v a+(δ Y).p u v b=0:=z5 Prod.fst h
     simpa[(s0 (by omega) u v).elim a 0] using h'
    else ⟨0,zP ((s0 hn u v).elim ..) ((s1 (by omega) u v).elim ..)⟩,
    λ_ _=>⟨0,t5 _,0,Subsingleton.elim ..⟩⟩⟩
def nq:QB K V where
 S r s:=zR s r->K
 A _ _:=zJ
 M _ _:=zJ
 L e _:=
  {toFun:=λf t=>f (t.cons e)
   map_add':=λ_ _=>rfl,map_smul':=λ_ _=>rfl}
 R e _:=
  {toFun:=λf t=>f (e.toPath.comp t)
   map_add':=λ_ _=>rfl,map_smul':=λ_ _=>rfl}
 C e1 e2 f:=z1 λt=>z5 f (Path.comp_cons e2.toPath t e1).symm
def mu [zI V][zE V]
  [zB V][zG V]
  (X:QB K V) (u v:V):
  (j5 (cz (K:=K) (V:=V)) X).S u v→ₗ[K](X.S u v→ₗ[K]K)→ₗ[K]K:=
 let s (w:V) (p:zR u w):
   (j5 (cz (K:=K) (V:=V)) X).S u v→ₗ[K](X.S u v→ₗ[K]K)→ₗ[K]K:=
  ⟨⟨λf=>(LinearMap.proj p).comp ((f w).comp (LinearMap.lcomp K K (X.l p v))),λ_ _=>rfl⟩,λ_ _=>rfl⟩
 ∑w,∑p:zR u w,s w p
lemma lO [zI V][zE V]
  [zB V][zG V]
  (X:QB K V) (u v:V) (f:(j5 (cz (K:=K) (V:=V)) X).S u v)
  (α:X.S u v→ₗ[K]K):
  mu X u v f α=∑w,∑p:zR u w,f w (α.comp (X.l p v)) p:=by
 let ev:((j5 (cz (K:=K) (V:=V)) X).S u v→ₗ[K](X.S u v→ₗ[K]K)→ₗ[K]K) →+ K:=
  mk' (λg=>g f α) λ_ _=>rfl
 exact(s6 ev _ _).trans (zC λ_ _=>s6 ev _ _)
lemma jJ [zI V][zE V][zA V]
  [zB V][zG V]
  (X:QB K V) (hX:∀u v,zF K (X.S u v)):
  ∃ ε:Hom (j5 (cz (K:=K) (V:=V)) X) X,∀u v f (α:X.S u v→ₗ[K]K),
    α (ε.p u v f)=∑w,∑p:zR u w,f w (α.comp (X.l p v)) p:=by
 let bd u v:((X.S u v→ₗ[K]K)→ₗ[K]K)≃ₗ[K]X.S u v:=
  have:=hX u v;(evalEquiv K (X.S u v)).symm
 have hbd (u v f) (α:X.S u v→ₗ[K]K):
    α (bd u v (mu X u v f))=∑w,∑p:zR u w,f w (α.comp (X.l p v)) p:=
  (have:=hX u v;z7 ((evalEquiv K _).apply_symm_apply _) α).trans
    (lO X u v f α)
 have j (u v) (x y:X.S u v) (h:∀ α:X.S u v→ₗ[K]K,α x=α y):x=y:=
  have:=hX u v;(evalEquiv K _).injective (nM h)
 have lp1 {a b c:V} (e:a⟶b) (z:X.S b c):X.l e.toPath c z=X.L e c z:=by change X.l (.cons .nil e) c z=_;rw[l,l];rfl
 have rp1 {a b c:V} (e:a⟶b) (z:X.S c a):X.rP e.toPath c z=X.R e c z:=by change X.rP (.cons .nil e) c z=_;rw[rP,rP];rfl
 exact⟨⟨λu v=>(bd u v).toLinearMap.comp (mu X u v),
   λ{W7 W8} e v f=>j W7 v _ _ λα=>
     (hbd W7 v _ α).trans<|(zC λw _=>Finset.sum_comm.trans<|
      zC λW9 _=>(aE (e.toPath.comp W9)
       (λp=>if e.toPath.comp W9=p then f w (α.comp (X.l p v)) W9 else 0)
       λ_ h=>t6 h.symm).trans<|(t7 rfl).trans<|
       z5 (f w · W9)<|nM λx=>z5 α ((X.lactPath_comp e.toPath W9 v x).trans (lp1 e _))).trans
      (hbd W8 v f (α.comp (X.L e v))).symm,
   λe u f=>j u _ _ _ λα=>
     (hbd u _ _ α).trans<|(zC λw _=>zC λp _=>
      z5 (f w · p) (nM λx=>z5 α<|
       (z5 (X.l p _ ·) (rp1 e x)).symm.trans<|
       (X.lactPath_ractPath p e.toPath x).trans (rp1 e _))).trans
      (hbd u _ f (α.comp (X.R e u))).symm⟩,
  hbd⟩
lemma mW [zI V][zE V][zA V]
  [zB V][zG V]
  (M:V->Type 1) [∀w,y0 (M w)]
  (act:∀{W7 W8:V},(W7⟶W8)->M W8 →+ M W7) (u:V)
  (g:∀a:oX V,zR u a.1->M a.2.1):
  (∑w,∑p:zR u w,
   (@Path.rec V _ u (λ{b} _=>M b →+ M u) (.id _)
    (λ_ e ih=>ih.comp (act e)) w p)
    ((∑W7,∑e:W7⟶w,∑p1,if p1.cons e=p then g ⟨W7,w,e⟩ p1 else 0) -
     ∑W8,∑e:w⟶W8,act e (g ⟨w,W8,e⟩ p)))=0:=by
 obtain⟨s1,s2,_⟩:=eh M act u
 let d:∀w,zR u w->M w:=λw p=>
  (∑W7,∑e:W7⟶w,∑p1,if p1.cons e=p then g ⟨W7,w,e⟩ p1 else 0) -
   ∑W8,∑e:w⟶W8,act e (g ⟨w,W8,e⟩ p)
 have h:=z9 (z9 (s2 d) u) .nil
 rw[s1 g,oH,oH] at h;dsimp only at h
 rw[s8 rfl,t7 rfl] at h
 exact add_left_cancel (h.trans (t9 _).symm)
lemma j0 [zI V][zE V][zA V]
  [zB V][zG V]
  (X:QB K V) (hX:∀u v,zF K (X.S u v))
  (ε:Hom (j5 (cz (K:=K) (V:=V)) X) X)
  (hε0:∀u v f (α:X.S u v→ₗ[K]K),α (ε.p u v f)=∑w,∑p:zR u w,f w (α.comp (X.l p v)) p)
  (u v:V):l8 ((j4 X (cz (K:=K) (V:=V))).p u v) (ε.p u v):=by
 let R:=cz (K:=K) (V:=V)
 have j (x y:X.S u v) (h:∀ α:X.S u v→ₗ[K]K,α x=α y):x=y:=
  have:=hX u v;(evalEquiv K _).injective (nM h)
 let M (w:V):=(X.S w v→ₗ[K]K)→ₗ[K]K
 let act {W7 W8:V} (e:W7⟶W8):M W8 →+ M W7:=
  mk' (λβ=>β.comp (LinearMap.lcomp K K (X.L e v))) λ_ _=>rfl
 let actP {a b:V} (p:zR a b):M b →+ M a:=
  @Path.rec V _ a (λ{b} _=>M b →+ M a) (.id _) (λ_ e ih=>ih.comp (act e)) b p
 obtain⟨s1,s2,_⟩:=eh M act u
 have hP:∀{a b}(p:zR a b) (β:M b) α,
    actP p β α=β (α.comp (X.l p v)):=λp=>by
  induction p with
  | nil=>exact λ_ _=>by rw[l];rfl
  | cons p e ih=>exact λβ α=>(ih (act e β) α).trans (by rw[l];rfl)
 let t0 (f:(j5 R X).S u v) (w:V) (p:zR u w):M w:=
  ⟨⟨λα=>f w α p,λx y=>z9 (s5 (f w) x y) p⟩,λc x=>z9 (s7 (f w) c x) p⟩
 let t1 (g:(kC R X).S u v) (a:oX V) (p:zR u a.1):M a.2.1:=
  ⟨⟨λα=>g a α p,λx y=>z9 (s5 (g a) x y) p⟩,λc x=>z9 (s7 (g a) c x) p⟩
 let u1 (G:∀a:oX V,zR u a.1->M a.2.1):(kC R X).S u v:=
  λa=>⟨⟨λα p=>G a p α,λx y=>z1 λp=>(G a p).map_add x y⟩,λc x=>z1 λp=>(G a p).map_smul c x⟩
 let evM {w:V} (α:X.S w v→ₗ[K]K):M w →+ K:=
  mk' (λβ=>β α) λ_ _=>rfl
 have hd:∀g w p α,(j4 X R).p u v g w α p=
    ((∑W7,∑e:W7⟶w,∑p1,if p1.cons e=p then t1 g ⟨W7,w,e⟩ p1 else 0) -
     ∑W8,∑e:w⟶W8,act e (t1 g ⟨w,W8,e⟩ p)) α:=λg w p α=>
  ((z9 (ft X R u v g w α) p).trans<|
    bR (ι:=V) (mk' (λf:zR u w->K=>f p) λ_ _=>rfl)
     (λW7 (e:W7⟶w)=>R.R e u (g ⟨W7,w,e⟩ α))
     (λW8 (e:w⟶W8)=>g ⟨w,W8,e⟩ (α.comp (X.L e v)))).trans<|
  (z6 (· - ·)
    (zC λW7 _=>zC λe _=>
     (zC λp1 _=>by
      by_cases hp:p1.cons e=p
      · rw[t7 hp,t7 hp];rfl
      · rw[t6 hp,t6 hp];rfl).trans
       (s6 (evM α) (λp1=>if p1.cons e=p then t1 g ⟨W7,w,e⟩ p1 else 0) _).symm)
    rfl).trans
     (bR (ι:=V) (evM α)
     (λW7 (e:W7⟶w)=>∑p1,if p1.cons e=p then t1 g ⟨W7,w,e⟩ p1 else 0)
     (λW8 (e:w⟶W8)=>act e (t1 g ⟨w,W8,e⟩ p))).symm
 have hε:∀f α,α (ε.p u v f)=(∑w,∑p,actP p (t0 f w p)) α:=λf α=>
  (hε0 u v f α).trans<|(zC λw _=>
    (zC λp _=>(hP p (t0 f w p) α).symm).trans (s6 (evM α) (λp=>actP p (t0 f w p)) _).symm).trans
     (s6 (evM α) (λw=>∑p,actP p (t0 f w p)) _).symm
 refine⟨λg1 g2 hg=>z1 λa=>nM λα=>z1 λp=>by
    have h0:(j4 X R).p u v (g1-g2)=0:=by rw[r4,hg,sub_self]
    refine nJ<|(z7 (z9 (z9 (s1 (t1 (g1-g2))) a) p) α).symm.trans ?_
    have hz:∀w q,((∑W7,∑e:W7⟶w,∑p1,if p1.cons e=q then
      t1 (g1-g2) ⟨W7,w,e⟩ p1 else 0)-∑W8,∑e:w⟶W8,
      act e (t1 (g1-g2) ⟨w,W8,e⟩ q))=0:=λw q=>
     nM λβ=>(hd (g1-g2) w q β).symm.trans (by rw[h0];rfl)
    exact z7 (z8 λw _=>z8 λq _=>
     by dsimp only;rw[hz w ((p.cons a.2.2).comp q)];exact map_zero (actP q)) α,
  λx=>
    let k:(j5 R X).S u v:=λw=>
     ⟨⟨λα p=>if hk:u=w then if p=hk▸.nil then α (hk▸x) else 0 else 0,
      λa b=>z1 λp=>by
       change (if hk:u=w then if p=hk▸.nil then a (hk▸x)+b (hk▸x) else 0 else 0)=
        (if hk:u=w then if p=hk▸.nil then a (hk▸x) else 0 else 0) +
        (if hk:u=w then if p=hk▸.nil then b (hk▸x) else 0 else 0)
       split_ifs
       · rfl
       · exact(t9 (0:K)).symm
       · exact(t9 (0:K)).symm⟩,
      λc a=>z1 λp=>by
       change (if hk:u=w then if p=hk▸.nil then c*a (hk▸x) else 0 else 0)=
        c*(if hk:u=w then if p=hk▸.nil then a (hk▸x) else 0 else 0)
       split_ifs
       · rfl
       · exact(mul_zero c).symm
       · exact(mul_zero c).symm⟩
    ⟨k,j _ _ λα=>(hε0 u v k α).trans<|
     (aE u (λw=>∑p:zR u w,k w (α.comp (X.l p v)) p)
      λ_ h=>z8 λ_ _=>s9 h.symm).trans<|
      (aE (.nil:zR u u) (λp=>k u (α.comp (X.l p v)) p)
       λ_ h=>(s8 rfl).trans (t6 h)).trans
        ((s8 rfl).trans ((t7 (rfl:(.nil:zR u u)= .nil)).trans
         (by rw[l];rfl)))⟩,
  λg=>j _ _ λα=>((hε _ α).trans<|(z7
    ((zC λw _=>zC λp _=>
     z5 (actP p) (nM (hd g w p))).trans
      (mW M act u (t1 g))) α).trans rfl).trans (t5 α).symm,
  λf hf=>
    let gf:=u1 λa p1=>∑w,∑q:zR a.2.1 w,
     actP q (t0 f w ((p1.cons a.2.2).comp q))
    ⟨gf,z1 λw=>nM λα=>z1 λp=>by
     have a0:(∑w',∑p',actP p' (t0 f w' p'))=0:=
      nM λβ=>(hε f β).symm.trans (by rw[hf,t5];rfl)
     have hz:(if hk:u=w then if p=hk▸(.nil:zR u u) then
       hk▸(∑w',∑p',actP p' (t0 f w' p')) else (0:M w) else 0) α=0:=by
      by_cases hk:u=w
      · subst hk;rw[s8 rfl,a0];split_ifs <;> rfl
      · rw[s9 hk];rfl
     exact(hd gf w p α).trans ((t9 _).symm.trans ((z5 (_ + ·) hz.symm).trans (z7 (z9 (z9 (s2 (t0 f)) w) p) α)))⟩⟩
lemma fU[zI V][zE V][zA V][zB V][zG V](X:QB K V)(hX:∀u v,zF K (X.S u v)):be (bK X (a9 0 (cz (K:=
  K) (V:=V)))) (a9 0 X):=
 let⟨ε,hε0⟩:=jJ X hX
 fb (λY=>j5 Y X) (λY=>kC Y X) (iB X) (gC X)
  (j4 X) _ _ (fd X)
  (λ_ _=>⟨λ_ _=>z1 λ_=>nM λ_=>(b5 _ _).elim ..⟩)
  (λ_ _=>⟨λ_ _=>z1 λ_=>nM λ_=>(b5 _ _).elim ..⟩)
  (cz (K:=K) (V:=V)) X ε (j0 X hX ε hε0)
def fh[zI V][zE V][zB V][zG V]:Hom (e9 (cz (K:=
   K) (V:=V))) (nq (K:=K) (V:=V)):=
 ⟨λ_ s=>⟨⟨λf t=>∑W5,∑q:zR W5 s,f W5 (q.comp t) q,
   λ_ _=>z1 λ_=>(zC λ_ _=>o1).trans o1⟩,
   λ_ _=>z1 λ_=>(zC λ_ _=>(o6 ..).symm).trans (o6 ..).symm⟩,
  λe _ f=>z1 λt=>zC λ_ _=>zC λq _=>z5 (f _ · q) (Path.comp_cons q t e).symm,
  λe _ f=>z1 λt=>
    zC λ_ _=>Finset.sum_comm.trans<|
      zC λq1 _=>(aE (q1.cons e)
       (λq=>if q1.cons e=q then f _ (q.comp t) q1 else 0) λ_ h=>t6 h.symm).trans
        ((t7 rfl).trans (z5 (f _ · q1) ((q5 q1 e▸Path.comp_assoc q1 e.toPath t))))⟩
lemma gy [zI V][zE V][zA V]
  [zB V][zG V]
  (r s:V) (g:(e8 (cz (K:=K) (V:=V))).S r s) (W5:V)
  (q:zR W5 s) (p:zR W5 r):
  (cj (cz (K:=K) (V:=V))).p r s g W5 p q=
   ((∑v2,∑e:W5⟶v2,∑q1,
     if e.toPath.comp q1=q then (λp'=>-g ⟨W5,v2,e⟩ p' q1) else 0) -
    ∑v1,∑e:v1⟶W5,(λp':zR W5 r=>-g ⟨v1,W5,e⟩ (e.toPath.comp p') q)) p:=by
 let R:=cz (K:=K) (V:=V)
 let c:(zR W5 r->K) →+ K:=mk' (λφ=>φ p) λ_ _=>rfl
 let j (b:oX V) (q':zR b.2.1 s) (p':zR b.1 r):=-g b p' q'
 have h1:(∑v1,∑e:v1⟶W5,g ⟨v1,W5,e⟩ (e.toPath.comp p) q)=
   -((∑v1,∑e:v1⟶W5,λp'=>j ⟨v1,W5,e⟩ q (e.toPath.comp p'): zR W5 r->K) p):=
  ((z5 Neg.neg<|
   (s6 c (λv1=>∑e:v1⟶W5,λp'=>j ⟨v1,W5,e⟩ q (e.toPath.comp p')) univ).trans<|
   (zC λv1 _=>
    (s6 c (λe:v1⟶W5=>λp'=>j ⟨v1,W5,e⟩ q (e.toPath.comp p')) univ).trans
     (oa (f:=λe:v1⟶W5=>g ⟨v1,W5,e⟩ (e.toPath.comp p) q))).trans
   (oa (f:=λv1=>∑e:v1⟶W5,g ⟨v1,W5,e⟩ (e.toPath.comp p) q))).trans
    (neg_neg _)).symm
 have h2: -(∑v2,∑e:W5⟶v2,∑q1,if e.toPath.comp q1=q then g ⟨W5,v2,e⟩ p q1 else 0)=
   (∑v2,∑e:W5⟶v2,∑q1,if e.toPath.comp q1=q then j ⟨W5,v2,e⟩ q1 else 0:
    zR W5 r->K) p:=
  ((oa (f:=λv2=>∑e:W5⟶v2,∑q1,
    if e.toPath.comp q1=q then g ⟨W5,v2,e⟩ p q1 else 0)).symm.trans<|
   zC λv2 _=>
   (oa (f:=λe:W5⟶v2=>∑q1,
    if e.toPath.comp q1=q then g ⟨W5,v2,e⟩ p q1 else 0)).symm.trans<|
   zC λe _=>
    ((oa (f:=λq1=>
     if e.toPath.comp q1=q then g ⟨W5,v2,e⟩ p q1 else 0)).symm.trans<|
     zC λq1 _=>by
      by_cases k:e.toPath.comp q1=q
      · rw[t7 k,t7 k];rfl
      · rw[t6 k,t6 k,neg_zero];rfl).trans
    (s6 c (λq1=>
     if e.toPath.comp q1=q then j ⟨W5,v2,e⟩ q1 else 0) univ).symm).trans<|
  (zC λv2 _=>(s6 c (λe:W5⟶v2=>
   ∑q1,if e.toPath.comp q1=q then j ⟨W5,v2,e⟩ q1 else 0) univ).symm).trans
  (s6 c (λv2=>∑e:W5⟶v2,
   ∑q1,if e.toPath.comp q1=q then j ⟨W5,v2,e⟩ q1 else 0) univ).symm
 exact(bR (ι:=V) (mk' (λf:zR W5 s->K=>f q) λ_ _=>rfl)
  (λv1 (e:v1⟶W5)=>g ⟨v1,W5,e⟩ (e.toPath.comp p))
  (λv2 (e:W5⟶v2)=>R.L e s (g ⟨W5,v2,e⟩ p))).trans<|
  (pd ..).trans<|(z6 (· + ·) h1 h2).trans<|
  (add_comm ..).trans (pd ..).symm
lemma lk [zI V][zE V][zA V]
  [zB V][zG V]
  (r s:V) (f:(e9 (cz (K:=K) (V:=V))).S r s)
  (hf:(fh (K:=K) (V:=V)).p r s f=0):
  ∃g,(cj (cz (K:=K) (V:=V))).p r s g=f:=by
 let R:=cz (K:=K) (V:=V)
 let h (b:oX V) (p:zR b.1 r) (q1:zR b.2.1 s):K:=
  ∑w,∑q':zR w b.1,f w (q'.comp p) (q'.comp (b.2.2.toPath.comp q1))
 let g0:(e8 R).S r s:=λb p q1=>-h b p q1
 refine⟨g0,z3 λW5 p q=>?_⟩
 have hL:(cj R).p r s g0 W5 p q=
   (∑v2,∑e:W5⟶v2,∑q1,if e.toPath.comp q1=q then h ⟨W5,v2,e⟩ p q1 else 0) -
    ∑v1,∑e:v1⟶W5,h ⟨v1,W5,e⟩ (e.toPath.comp p) q:=by
  refine(bR (ι:=V) (mk' (λφ:zR W5 s->K=>φ q)
   λ_ _=>rfl) (λv1 (e:v1⟶W5)=>g0 ⟨v1,W5,e⟩ (e.toPath.comp p))
   (λv2 (e:W5⟶v2)=>R.L e s (g0 ⟨W5,v2,e⟩ p))).trans ?_
  have s1:(∑v1,∑e:v1⟶W5,g0 ⟨v1,W5,e⟩ (e.toPath.comp p) q)=
    -∑v1,∑e:v1⟶W5,h ⟨v1,W5,e⟩ (e.toPath.comp p) q:=
   (zC λv1 _=>oa
    (f:=λe:v1⟶W5=>h ⟨v1,W5,e⟩ (e.toPath.comp p) q)).trans
     (oa (f:=λv1=>∑e:v1⟶W5,h ⟨v1,W5,e⟩ (e.toPath.comp p) q))
  have s2:(∑v2,∑e:W5⟶v2,∑q1,if e.toPath.comp q1=q then g0 ⟨W5,v2,e⟩ p q1 else 0)=
    -∑v2,∑e:W5⟶v2,∑q1,if e.toPath.comp q1=q then h ⟨W5,v2,e⟩ p q1 else 0:=
   (zC λv2 _=>(zC λe _=>
    (zC λq1 _=>by
     by_cases c:e.toPath.comp q1=q
     · rw[t7 c,t7 c]
     · rw[t6 c,t6 c,neg_zero]).trans
      (oa (f:=λq1=>
      if e.toPath.comp q1=q then h ⟨W5,v2,e⟩ p q1 else 0))).trans
    (oa (f:=λe:W5⟶v2=>∑q1,
     if e.toPath.comp q1=q then h ⟨W5,v2,e⟩ p q1 else 0))).trans
    (oa (f:=λv2=>∑e:W5⟶v2,∑q1,
     if e.toPath.comp q1=q then h ⟨W5,v2,e⟩ p q1 else 0))
  exact(z6 (· - ·) s1 s2).trans (neg_sub_neg _ _)
 have hw (w:V):(∑v1,∑e:v1⟶W5,∑q':zR w v1,
   f w (q'.comp (e.toPath.comp p)) (q'.comp (e.toPath.comp q))) +
   (if hk:W5=w then f w (hk▸p) (hk▸q) else 0)=
   ∑r':zR w W5,f w (r'.comp p) (r'.comp q):=by
  let F (r':zR w W5):K:=f w (r'.comp p) (r'.comp q)
  have hce {v1:V} (e:v1⟶W5) (q':zR w v1):
    f w (q'.comp (e.toPath.comp p)) (q'.comp (e.toPath.comp q))=F (q'.cons e):=
   z6 (f w)
    ((Path.comp_assoc q' e.toPath p).symm.trans (z5 (·.comp p) (q5 q' e)))
    ((Path.comp_assoc q' e.toPath q).symm.trans (z5 (·.comp q) (q5 q' e)))
  have h1:(∑v1,∑e:v1⟶W5,∑q':zR w v1,
    f w (q'.comp (e.toPath.comp p)) (q'.comp (e.toPath.comp q)))=
    ∑r':zR w W5,∑v1,∑e:v1⟶W5,∑q':zR w v1,
     if q'.cons e=r' then F r' else 0:=
   (zC λv1 _=>(zC λe _=>
    (zC λq' _=>(hce e q').trans<|
     (t7 (rfl:q'.cons e=q'.cons e)).symm.trans
      (aE (q'.cons e) (λr'=>if q'.cons e=r' then F r' else 0)
       λ_ k=>t6 k.symm).symm).trans o8).trans
    o8).trans o8
  have h2:(if hk:W5=w then f w (hk▸p) (hk▸q) else 0)=
    ∑r':zR w W5,
     if hk:w=W5 then if r'=hk▸(.nil:zR w w) then F r' else 0 else 0:=by
   by_cases hk:W5=w
   ·
    subst hk;exact(s8 rfl).trans<|
     (z6 (f W5) p.nil_comp.symm q.nil_comp.symm).trans<|
     (t7 (rfl:(.nil:zR W5 W5)= .nil)).symm.trans<|
     (s8 (rfl:W5=W5)).symm.trans (aE (.nil:zR W5 W5)
      (λr'=>if hk:W5=W5 then if r'=hk▸.nil then F r' else 0 else 0)
      λ_ k=>(s8 rfl).trans (t6 k)).symm
   · exact(s9 hk).trans (z8 λ_ _=>s9 (Ne.symm hk)).symm
  refine(z6 (· + ·) h1 h2).trans (Finset.sum_add_distrib.symm.trans (zC λr' _=>?_))
  cases r' with
  | nil=>
   exact(z6 (· + ·) (z8 λ_ _=>z8 λ_ _=>
    z8 λ_ _=>t6 λk=>by cases k)
    ((s8 rfl).trans (t7 rfl))).trans (t8 _)
  | @cons v1 _ q' e=>
   have aL:(∑j,∑e':j⟶W5,∑q'':zR w j,
     if q''.cons e'=q'.cons e then F (q'.cons e) else 0)=F (q'.cons e):=
    (aE v1 (λj=>∑e':j⟶W5,∑q'':zR w j,
     if q''.cons e'=q'.cons e then F (q'.cons e) else 0) λ_ k=>
     z8 λ_ _=>z8 λ_ _=>
      t6 λm=>by cases m;exact k rfl).trans<|
    (aE e (λe':v1⟶W5=>∑q'':zR w v1,
     if q''.cons e'=q'.cons e then F (q'.cons e) else 0) λ_ k=>
     z8 λ_ _=>t6 λm=>by cases m;exact k rfl).trans<|
    (aE q' (λq'':zR w v1=>
     if q''.cons e=q'.cons e then F (q'.cons e) else 0) λ_ k=>
     t6 λm=>by cases m;exact k rfl).trans (t7 rfl)
   have ad:(if hk:w=W5 then if q'.cons e=hk▸(.nil:zR w w) then
     F (q'.cons e) else 0 else 0)=0:=by
    by_cases hk:w=W5
    · subst hk;exact(s8 rfl).trans (t6 λm=>by cases m)
    · exact s9 hk
   exact(z6 (· + ·) aL ad).trans (t9 _)
 have hB:(∑v1,∑e:v1⟶W5,h ⟨v1,W5,e⟩ (e.toPath.comp p) q)+f W5 p q=
   ∑w,∑r':zR w W5,f w (r'.comp p) (r'.comp q):=by
  have s1:(∑v1,∑e:v1⟶W5,h ⟨v1,W5,e⟩ (e.toPath.comp p) q)=
    ∑w,∑v1,∑e:v1⟶W5,∑q':zR w v1,f w (q'.comp (e.toPath.comp p)) (q'.comp (e.toPath.comp q)):=
   (zC λv1 _=>o8).trans o8
  have s2:f W5 p q=∑w,if hk:W5=w then f w (hk▸p) (hk▸q) else 0:=
   (s8 (rfl:W5=W5)).symm.trans (aE W5
    (λw=>if hk:W5=w then f w (hk▸p) (hk▸q) else 0) λ_ k=>s9 k.symm).symm
  exact(z6 (· + ·) s1 s2).trans (Finset.sum_add_distrib.symm.trans (zC λw _=>hw w))
 have a0:∀{a b:V}(t:zR a b),(∃hk:a=b,t=hk▸.nil)\/
   ∃(v2:V)(e:a⟶v2) (q1:zR v2 b),t=e.toPath.comp q1:=λt=>by
  induction t with
  | nil=>exact .inl ⟨rfl,rfl⟩
  | cons t e ih=>
   rcases ih with ⟨hk,ht⟩ | ⟨v2,e0,q1,rfl⟩
   · cases hk;cases ht;exact .inr ⟨_,e,.nil,rfl⟩
   · exact .inr ⟨v2,e0,q1.cons e,rfl⟩
 have hA:(∑v2,∑e:W5⟶v2,∑q1,if e.toPath.comp q1=q then h ⟨W5,v2,e⟩ p q1 else 0)=
   ∑w,∑r':zR w W5,f w (r'.comp p) (r'.comp q):=by
  rcases a0 q with ⟨hk,c⟩ | ⟨W6,e0,q0,rfl⟩
  ·
   subst hk;subst c
   have h0:(∑v2,∑e:W5⟶v2,∑q1:zR v2 W5,
     if e.toPath.comp q1= .nil then h ⟨W5,v2,e⟩ p q1 else 0)=0:=
    z8 λ_ _=>z8 λe _=>z8 λq1 _=>
     t6 λm=>by have hl:=z5 Path.length m;rw[Path.length_comp,Path.length_toPath,Path.length_nil] at hl;omega
   exact h0.trans ((z9 hf p).symm.trans<|zC λw _=>zC λr' _=>z5 (f w (r'.comp p)) r'.comp_nil.symm)
  ·
   have hrv:∀{v2:V}(e:W5⟶v2) (q1:zR v2 s),
     al (e.toPath.comp q1)=Path.cons (V:=OppV V) (al q1) e:=λe q1=>by
    rw[ff,Quiver.Hom.toPath,al,al,Path.comp_nil];rfl
   have hci:∀{s' u x y:OppV V}{p1:zR s' x}{W9:zR s' y}
     {e1:x⟶u}{e2:y⟶u},
     p1.cons e1=W9.cons e2->∃hv:x=y,hv▸e1=e2/\hv▸p1=W9:=
    λm=>by cases m;exact⟨rfl,rfl,rfl⟩
   have hinj:∀{v2:V}{e:W5⟶v2}{q1:zR v2 s},
     e.toPath.comp q1=e0.toPath.comp q0->
     ∃hv:v2=W6,hv▸e=e0/\hv▸q1=q0:=λ{v2 e q1} m=>by
    obtain⟨hv,he,a3⟩:=hci ((hrv e q1).symm.trans ((z5 al m).trans (hrv e0 q0)))
    cases hv
    exact⟨rfl,he,(ae q1).symm.trans ((z5 a7 a3).trans (ae q0))⟩
   exact(aE W6 (λv2=>∑e:W5⟶v2,∑q1,
     if e.toPath.comp q1=e0.toPath.comp q0 then h ⟨W5,v2,e⟩ p q1 else 0)
     λ_ k=>z8 λ_ _=>z8 λ_ _=>t6 λm=>k (hinj m).1).trans<|
    (aE e0 (λe:W5⟶W6=>∑q1,
     if e.toPath.comp q1=e0.toPath.comp q0 then h ⟨W5,W6,e⟩ p q1 else 0)
     λ_ k=>z8 λ_ _=>t6 λm=>
      let⟨hv,he,_⟩:=hinj m;by cases hv;exact k he).trans<|
    (aE q0 (λq1=>
     if e0.toPath.comp q1=e0.toPath.comp q0 then h ⟨W5,W6,e0⟩ p q1 else 0)
     λ_ k=>t6 λm=>
      let⟨hv,_,c⟩:=hinj m;by cases hv;exact k c).trans (t7 rfl)
 rw[hL,hA,<-hB,ow]
lemma fy [zI V][zE V][zA V]
  [zB V][zG V]
  (r s:V):
  oM ((cj (cz (K:=K) (V:=V))).p r s)/\
   ∀g,(fh (K:=K) (V:=V)).p r s
    ((cj (cz (K:=K) (V:=V))).p r s g)=0:=by
 let R:=cz (K:=K) (V:=V)
 let act {j c:V} (e:j⟶c):(zR j r->K) →+ (zR c r->K):=
  mk' (λφ p=>φ (e.toPath.comp p)) λ_ _=>rfl
 let actP {a b:V} (q:zR a b):(zR a r->K) →+ (zR b r->K):=
  @Path.rec V _ a (λ{b} _=>(zR a r->K) →+ (zR b r->K)) (.id _) (λ_ e ih=>(act e).comp ih) b q
 obtain⟨s1,_,_,s4⟩:=gR (λw=>zR w r->K) act s
 have hP:∀{a b}(q:zR a b) φ p,actP q φ p=φ (q.comp p):=λq=>by
  induction q with
  | nil=>exact λφ p=>z5 φ p.nil_comp.symm
  | cons q e ih=>exact λφ p=>
   (ih φ (e.toPath.comp p)).trans (z5 φ (Path.comp_assoc q e.toPath p).symm)
 let evT (t:zR s r):(zR s r->K) →+ K:=
  mk' (λφ=>φ t) λ_ _=>rfl
 let t1 (g:(e8 R).S r s) (b:oX V) (q:zR b.2.1 s)
   (p:zR b.1 r):=-g b p q
 exact⟨λg1 g2 hg=>nJ<|z3 λb p q=>
   neg_eq_zero.mp<|(z9 (z9 (z9 (s1 (t1 (g1-g2))) b) q) p).symm.trans<|by
    have h0:(cj R).p r s (g1-g2)=0:=by rw[r4,hg,sub_self]
    have hz (W5 q'):((∑c,∑e:W5⟶c,∑q1,if e.toPath.comp q1=q' then
      t1 (g1-g2) ⟨W5,c,e⟩ q1 else 0)-∑j,∑e:j⟶W5,
      act e (t1 (g1-g2) ⟨j,W5,e⟩ q'))=0:=
     z1 λp'=>(gy r s (g1-g2) W5 q' p').symm.trans (by rw[h0];rfl)
    exact z9 (z8 λw _=>z8 λq' _=>by
     dsimp only;rw[hz w (q'.comp (b.2.2.toPath.comp q))];exact map_zero (actP q')) p,
  λg=>z1 λt=>
   let d (W5:V) (q:zR W5 s):=
    (∑c,∑e:W5⟶c,∑q1,if e.toPath.comp q1=q then t1 g ⟨W5,c,e⟩ q1 else 0) -
     ∑j,∑e:j⟶W5,act e (t1 g ⟨j,W5,e⟩ q)
   (zC λW5 _=>(zC λq _=>
    (hP q (λp=>(cj R).p r s g W5 p q) t).symm.trans (z5 (λk=>actP q k t) (funext (gy r s g W5 q)))).trans
     (s6 (evT t) (λq=>actP q (d W5 q)) univ).symm).trans
   ((s6 (evT t) (λW5=>∑q,actP q (d W5 q)) univ).symm.trans (z9 (s4 (t1 g)) t))⟩
lemma jQ [zI V][zE V][zA V]
  [zB V][zG V]
  (r s:V):
  l8 ((cj (cz (K:=K) (V:=V))).p r s) ((fh (K:=K) (V:=V)).p r s):=
 ⟨(fy r s).1,
  λφ=>
   let fφ:(e9 (cz (K:=K) (V:=V))).S r s:=λW5 p q=>
    if hk:s=W5 then if q=hk▸(.nil:zR s s) then
     (hk▸φ:zR W5 r->K) p else 0 else 0
   ⟨fφ,z1 λt=>
    (aE s (λW5=>∑q:zR W5 s,fφ W5 (q.comp t) q) λ_ h=>z8 λ_ _=>s9 h.symm).trans<|
    (aE (.nil:zR s s) (λq=>fφ s (q.comp t) q) λ_ h=>(s8 rfl).trans (t6 h)).trans<|
    (s8 rfl).trans<|(t7 (rfl:(.nil:zR s s)= .nil)).trans (z5 φ t.nil_comp)⟩,
  (fy r s).2,
  lk r s⟩
lemma f9[zI V][zE V][zA V][zB V][zG V]:be (aj (a9 0 (cz (K:=
  K) (V:=V)))) (a9 0 (nq (K:=K) (V:=V))):=
 fb e9 e8 bX d8 cj _ _ cV
  (λ_ _=>⟨λ_ _=>z2 λ_ _=>(b5 _ _).elim ..⟩)
  (λ_ _=>⟨λ_ _=>z2 λ_ _=>(b5 _ _).elim ..⟩)
  (cz (K:=K) (V:=V)) nq fh jQ
def swapBDaIso:d0 (gU (nq (K:=
  K) (V:=V))) (nq (K:=K) (V:=OppV V)):=
 cX
  {p:=λ_ _=>{toFun:=λf p=>f (a7 p),map_add':=λ_ _=>rfl,map_smul':=λ_ _=>rfl},J:=λe _ f=>z1 λp=>
    z5 f (by rw[a7]:a7 (p.cons e)=_).symm,
   G:=λe _ f=>z1 λp=>z5 f (by
    have ht:a7 e.toPath=Quiver.Hom.toPath (V:=V) e:=by rw[Quiver.Hom.toPath,a7,a7,Path.comp_nil]
    rw[dk,ht];rfl)}
  λ_ _=>nC ⟨λg q=>g (al q),
   λf=>z1 λq=>z5 f (ae q),
   λg=>z1 λp=>z5 g (aA p)⟩
lemma cQ(k:ℤ)(Y:QB K V):be (f6 (a9 k Y)) (a9 k (gU Y)):=
 d2
  {f:=λn=>if hn:n=k then
     Hom.comp (dw k n hn (gU Y)) (lP (V:=V) (di k n hn Y))
    else Hom.zero _ _,
   C:=λ_=>Hom.ext λ_ _ _=>by
    dsimp only[Hom.comp,LinearMap.comp_apply];exact(map_zero _).symm}
  λn a b=>by
   dsimp only;by_cases hn:n=k
   ·
    rw[s8 hn];exact(eU k n hn (gU Y) a b).comp
     (dh k n hn Y b.val a.val)
   · rw[s9 hn];exact⟨λ_ _ _=>(ck k n hn Y b.val a.val).elim _ _,λy=>⟨0,(ck k n hn (gU Y) a b).elim _ y⟩⟩
lemma iO[zI V][zE V][zA V][zB V][zG V]:be (aR (a9 0 (cz (K:=
  K) (V:=V)))) (a9 0 (nq (K:=K) (V:=V))):=by
 classical
 exact swapCB_qeqB_iff.mp (oC _ _ _ (gj _)
  (oC _ _ _
   (bH (oC _ _ _ (cQ 0 _) (bi 0 k3)))
   (oC _ _ _ (f9 (K:=K) (V:=OppV V)) (oC _ _ _ (bi 0 swapBDaIso.symm) (oE _ _ (cQ 0 _))))))
lemma eY [zI V][zE V][zA V]
  [zB V][zG V] (m:ℕ):
  be (aR^[m] (a9 0 (cz (K:=K) (V:=V))))
   (aj^[m] (a9 0 (cz (K:=K) (V:=V)))):=by
 induction m with
 | zero=>exact oF _
 | succ m ih=>
  have hcomm:∀k (C:ac K V),
    be (aR (aj^[k] C)) (aj^[k] (aR C)):=λk=>by
   induction k with
   | zero=>exact λ_=>oF _
   | succ k ihk=>
    intro C;simp only[y9]
    exact oC _ _ _
     (oE _ _ (fz ((aj^[k]) C))) (bH (ihk C))
  simp only[y9]
  exact oC _ _ _ (k6 ih)
   (oC _ _ _ (hcomm m _) (by
    rw[<-oA aj m,Function.iterate_succ_apply aj m]
    exact bv m (oC _ _ _ iO (oE _ _ f9))))
lemma iP[zI V][zE V][zA V][zB V][zG V](m:ℕ):be (aD^[m] (a9 0 (cz (K:=
  K) (V:=V))))
   (aj^[2*m] (a9 0 (cz (K:=K) (V:=V)))):=by
 rw[two_mul,v3]
 exact oC _ _ _ (h7 m _)
  (bv m (eY m))
lemma eZ [zI V][zE V][zA V][zB V][zG V]{h:ℕ}{d:ℤ}(e:be (aj^[h] (a9 0 (cz (K:=
  K) (V:=V)))) (a9 d (cz (K:=K) (V:=V))))
  (X:QB K V) (hX:∀u v,zF K (X.S u v)):
  be (aj^[h] (a9 0 X)) (a9 d X):=by
 have hcomm:∀m C,be (aj^[m] (bK X C)) (bK X (aj^[m] C)):=λm=>by
  induction m with
  | zero=>exact λ_=>oF _
  | succ m ih=>
   intro C;simp only[y9]
   exact oC _ _ _ (bH (ih C)) (ij X _)
 have h1:be (aj^[h] (a9 0 X))
   (bK X (aj^[h] (a9 0 (cz (K:=K) (V:=V))))):=
  oC _ _ _ (bv h (oE _ _ (fU X hX))) (hcomm h _)
 have j:be (a9 d (cz (K:=K) (V:=V)))
   (bE d (a9 0 (cz (K:=K) (V:=V)))):=by
  have:=bD d 0 (cz (K:=K) (V:=V));rw[t8] at this
  exact oE _ _ this
 have c:be (bE d (a9 0 X)) (a9 d X):=by have:=bD d 0 X;rwa [t8] at this
 exact oC _ _ _ h1
  (oC _ _ _ (la X (oC _ _ _ e j)) (oC _ _ _ (kj X d _) (oC _ _ _ (fW d (fU X hX)) c)))
lemma gz [zI V][zE V][zA V][zB V][zG V]{h:ℕ}{d:ℤ}(hL:be (aj^[h] (a9 0 (cz (K:=
  K) (V:=V)))) (a9 d (cz (K:=K) (V:=V))))
  (hR:∀[∀a b:OppV V,zE (zR a b)],be (aj^[h] (a9 0 (cz (K:=K) (V:=OppV V)))) (a9 d (cz (K:=K) (V:=OppV V))))
  (X:QB K V) (hX:∀u v,zF K (X.S u v)):
  be (aD^[h] (a9 0 X)) (a9 (2*d) X):=by
 classical
 have swapCB_nakRBC_iter (m):∀C:ac K V,be (f6 (aR^[m] C)) (aj^[m] (f6 C)):=by
  induction m with
  | zero=>exact λ_=> .refl _
  | succ m ih=>
   intro C;simp only[y9]
   exact .trans _ _ _ (gj _) (bH (ih C))
 have e:be (aR^[h] (a9 0 X)) (a9 d X):=swapCB_qeqB_iff.mp
  (oC _ _ _ (swapCB_nakRBC_iter h _)
   (oC _ _ _ (bv h (cQ 0 X))
    (oC _ _ _
     (eZ hR (gU X) λa b=>hX b.val a.val)
     (oE _ _ (cQ d X)))))
 have c:be (a9 d X) (bE d (a9 0 X)):=by have:=bD d 0 X;rw[t8] at this;exact oE _ _ this
 have hcomm_sh:∀m (C:ac K V),
   be (aj^[m] (bE d C)) (bE d (aj^[m] C)):=λm=>by
  induction m with
  | zero=>exact λ_=>oF _
  | succ m ih=>
   intro C;simp only[y9]
   exact oC _ _ _ (bH (ih C)) (gl d _)
 have j:be (bE d (a9 d X)) (a9 (2*d) X):=by have:=bD d d X;rwa [<-two_mul] at this
 exact oC _ _ _ (h7 h _)
  (oC _ _ _ (bv h (oC _ _ _ e c)) (oC _ _ _ (hcomm_sh h _) (oC _ _ _ (fW d (eZ hL X hX)) j)))
end
section
variable {K V:Type}[Field K][Quiver.{1} V]
structure aa (K V:Type) [Field K][Quiver.{1} V]:Type 2 where
 S:V->Type 1
 A:∀u,y0 (S u)
 M:∀u,@Module K (S u) _ (A u).toAddCommMonoid
 act:∀{W7 W8:V},(W7⟶W8)->
  @LinearMap K K _ _ (RingHom.id K) (S W8) (S W7)
   (A W8).toAddCommMonoid (A W7).toAddCommMonoid (M W8) (M W7)
instance instQRepAdd (M:aa K V)(u:V):y0 (M.S u):=M.A u
instance instQRepMod (M:aa K V)(u:V):t4 K (M.S u):=M.M u
def aa.aP(M:aa K V):∀{u v:V},zR u v->(M.S v→ₗ[K]M.S u)
 | _,_,.nil=>LinearMap.id
 | _,_,.cons p e=>(M.aP p).comp (M.act e)
lemma aa.actPath_nil(M:aa K V){u:V}(x:M.S u):M.aP .nil x=x:=
 by simp only[aa.aP,LinearMap.id_apply]
lemma aa.actPath_cons(M:aa K V){u v w:V}(p:zR u v)(e:v⟶w)(x:M.S w):M.aP (p.cons e) x=M.aP p (M.act e x):=by simp only[aa.aP,x9]
lemma aa.actPath_comp(M:aa K V){a b c:V}(p:zR a b)(q:zR b c)(x:M.S c):M.aP (p.comp q) x=M.aP p (M.aP q x):=by
 induction q with
 | nil=>simp[aa.aP]
 | cons q e ih=>simp only[Path.comp_cons,aa.aP,x9,ih]
structure a6 (M N:aa K V):Type 1 where
 p:∀u:V,M.S u→ₗ[K]N.S u
 C:∀{W7 W8:V}(e:W7⟶W8) (x:M.S W8),p W7 (M.act e x)=N.act e (p W8 x)
lemma a6.ext{M N:aa K V}{f g:a6 M N}(h:f.p=g.p):f=g:=by cases f;cases g;cases h;rfl
def a6.id(M:aa K V):a6 M M:=⟨λ_=>LinearMap.id,λ_ _=>rfl⟩
def a6.comp{L M N:aa K V}(g:a6 M N)(f:a6 L M):a6 L N:=⟨λu=>(g.p u).comp (f.p u),λe x=>(z5 _ (f.C e x)).trans (g.C e _)⟩
instance instAddCommGroupHomR (M N:aa K V):y0 (a6 M N) where
 zero:=⟨λ_=>0,λ_ _=>(t5 _).symm⟩
 add f g:=⟨λu=>f.p u+g.p u,λe x=>by
  simp only[LinearMap.add_apply,f.C,g.C,s5]⟩
 neg f:=⟨λu=>-f.p u,λe x=>by simp only[LinearMap.neg_apply,f.C,r3]⟩
 sub f g:=⟨λu=>f.p u-g.p u,λe x=>by
  simp only[LinearMap.sub_apply,f.C,g.C,r4]⟩
 nsmul n f:=⟨λu=>n•f.p u,λe x=>by
  simp only[LinearMap.smul_apply,f.C,map_nsmul]⟩
 zsmul n f:=⟨λu=>n•f.p u,λe x=>by
  simp only[LinearMap.smul_apply,f.C,map_zsmul]⟩
 add_assoc _ _ _:=a6.ext<|z1 λ_=>add_assoc _ _ _
 zero_add _:=a6.ext<|z1 λ_=>t8 _
 add_zero _:=a6.ext<|z1 λ_=>t9 _
 add_comm _ _:=a6.ext<|z1 λ_=>add_comm _ _
 neg_add_cancel _:=a6.ext<|z1 λ_=>oz _
 sub_eq_add_neg _ _:=a6.ext<|z1 λ_=>pd _ _
 nsmul_zero _:=a6.ext<|z1 λ_=>zero_smul ℕ _
 nsmul_succ _ _:=a6.ext<|z1 λ_=>succ_nsmul _ _
 zsmul_zero' _:=a6.ext<|z1 λ_=>zero_smul ℤ _
 zsmul_succ' _ _:=a6.ext<|z1 λ_=>SubNegMonoid.zsmul_succ' _ _
 zsmul_neg' _ _:=a6.ext<|z1 λ_=>SubNegMonoid.zsmul_neg' _ _
instance instModuleHomR (M N:aa K V):t4 K (a6 M N) where
 smul c f:=⟨λu=>c•f.p u,λe x=>by
  simp only[LinearMap.smul_apply,f.C,s7]⟩
 one_smul _:=a6.ext<|z1 λ_=>one_smul K _
 mul_smul _ _ _:=a6.ext<|z1 λ_=>mul_smul _ _ _
 smul_zero _:=a6.ext<|z1 λ_=>smul_zero _
 smul_add _ _ _:=a6.ext<|z1 λ_=>smul_add _ _ _
 add_smul _ _ _:=a6.ext<|z1 λ_=>add_smul _ _ _
 zero_smul _:=a6.ext<|z1 λ_=>zero_smul K _
structure aX (M N:aa K V):Type 1 where
 hom:a6 M N
 inv:a6 N M
 left_inv:∀u x,inv.p u (hom.p u x)=x
 right_inv:∀u y,hom.p u (inv.p u y)=y
lemma a6.comm_path{M N:aa K V}(f:a6 M N){u v:V}(p:zR u v)(x:M.S v):f.p u (M.aP p x)=N.aP p (f.p v x):=by
 induction p with
 | nil=>rw[M.actPath_nil,N.actPath_nil]
 | cons p e ih=>rw[M.actPath_cons,N.actPath_cons,<-f.C];exact ih (M.act e x)
def aX.refl(M:aa K V):aX M M:=⟨.id M,.id M,λ_ _=>rfl,λ_ _=>rfl⟩
def aX.symm{M N:aa K V}(e:aX M N):aX N M:=⟨e.inv,e.hom,e.right_inv,e.left_inv⟩
def aX.trans{L M N:aa K V}(e1:aX L M)(e2:aX M N):aX L N:=
 ⟨e2.hom.comp e1.hom,e1.inv.comp e2.inv,
  λu x=>(z5 (e1.inv.p u) (e2.left_inv u _)).trans (e1.left_inv u x),
  λu z=>(z5 (e2.hom.p u) (e1.right_inv u _)).trans (e2.right_inv u z)⟩
def aX.equiv{M N:aa K V}(e:aX M N)(u:V):M.S u≃ₗ[K]N.S u:=LinearEquiv.ofLinearMap (e.hom.p u) (e.inv.p u) (nM (e.right_inv u)) (nM (e.left_inv u))
def az {M N:aa K V} (f:a6 M N)
  (hf:∀u,oN (f.p u)):aX M N:=
 let eq u:=nU (f.p u) (hf u)
 {hom:=f
  inv:=⟨λu=>(eq u).symm.toLinearMap,λe y=>(eq _).injective<|by
   exact((eq _).apply_symm_apply _).trans ((z5 (N.act e) ((eq _).apply_symm_apply y)).symm.trans (f.C e _).symm)⟩,
  left_inv:=λu=>(eq u).symm_apply_apply,
  right_inv:=λu=>(eq u).apply_symm_apply}
def b4(M:aa K V):Prop:=∀u:V,Subsingleton (M.S u)
def ab(M:aa K V):Prop:=∀u:V,zF K (M.S u)
lemma bg {M N:aa K V} (e:aX M N) (h:b4 M):b4 N:=
 λu=>by have:=h u;exact(e.equiv u).symm.toEquiv.subsingleton
lemma bm {M N:aa K V} (e:aX M N) (h:ab M):ab N:=
 λu=>by have:=h u;exact Module.Finite.equiv (e.equiv u)
lemma de {U W:Type 1}[y0 U][t4 K U]
  [zF K U][y0 W][t4 K W][zF K W]:
  finrank K (U→ₗ[K]W)=finrank K U*finrank K W:=by
 classical
 let bU:=Module.Basis.ofVectorSpace K U
 let bW:=Module.Basis.ofVectorSpace K W
 have:=p5 (Module.Basis.ofVectorSpaceIndex K U)
 have:=p5 (Module.Basis.ofVectorSpaceIndex K W)
 have e:(U→ₗ[K]W)≃ₗ[K](Module.Basis.ofVectorSpaceIndex K U->
   Module.Basis.ofVectorSpaceIndex K W->K):=
  (bU.constr K (M':=W)).symm.trans (LinearEquiv.piCongrRight λ_=>bW.equivFun)
 rw[e.finrank_eq,Module.finrank_pi_fintype,Finset.sum_const,od,smul_eq_mul,Module.finrank_pi,Module.finrank_eq_card_basis bU,Module.finrank_eq_card_basis bW]
lemma kk{U:Type 1}[y0 U][t4 K U](h:Subsingleton (U→ₗ[K]K)):Subsingleton U:=
 ⟨λx y=>nJ<|ou λc=>by
  obtain⟨r,hr⟩:=(LinearMap.toSpanSingleton K U (x-y)).exists_leftInverse_of_injective
   (nz λa b e=>smul_left_injective K c e)
  have h1:r (x-y)=1:=by simpa using z7 hr (1:K)
  exact one_ne_zero (α:=K) (h1.symm.trans (by rw[h.elim r 0];rfl))⟩
def mD:aa K V:=⟨λ_=>PUnit.{2},λ_=>zJ,λ_=>zJ,λ_=>0⟩
def nm{ι:Type 1}(F:ι->aa K V):aa K V:=⟨λu=>∀i,(F i).S u,λ_=>zJ,λ_=>zJ,λe=>⟨⟨λf i=>(F i).act e (f i),λ_ _=>z1 λ_=>s5 _ _ _⟩,λ_ _=>z1 λ_=>s7 _ _ _⟩⟩
def bo (M N:aa K V):aa K V where
 S u:=M.S u×N.S u
 A _:=zJ
 M _:=zJ
 act e:=(M.act e).prodMap (N.act e)
def dO(M N:aa K V):a6 M (bo M N):=⟨λu=>LinearMap.inl K (M.S u) (N.S u),λ_ _=>zP rfl (t5 (N.act _)).symm⟩
def er(M N:aa K V):a6 N (bo M N):=⟨λu=>LinearMap.inr K (M.S u) (N.S u),λ_ _=>zP (t5 (M.act _)).symm rfl⟩
def cR(M N:aa K V):a6 (bo M N) M:=⟨λu=>LinearMap.fst K (M.S u) (N.S u),λ_ _=>rfl⟩
def cw(M N:aa K V):a6 (bo M N) N:=⟨λu=>LinearMap.snd K (M.S u) (N.S u),λ_ _=>rfl⟩
open scoped Classical in
def lU {M N:aa K V} (f:a6 M N):aa K V where
 S u:=ker (f.p u)
 A _:=zJ
 M _:=zJ
 act e:=(M.act e).restrict λx hx=>
  ny<|(f.C e x).trans ((z5 _ hx).trans (t5 _))
def mw{M N:aa K V}(f:a6 M N):a6 (lU f) M:=⟨λ_=>Submodule.subtype _,λ_ _=>rfl⟩
def kZ {M N:aa K V} (f:a6 M N):aa K V where
 S u:=N.S u⧸range (f.p u)
 A _:=zJ
 M _:=zJ
 act e:=mapQ _ _ (N.act e) λ_ ⟨x,hx⟩=>
  ⟨M.act e x,(f.C e x).trans (by rw[hx])⟩
def jz{M N:aa K V}(f:a6 M N):a6 N (kZ f):=⟨λ_=>zK _,λ_ _=>rfl⟩
def md {M N:aa K V} (f:a6 M N):aa K V where
 S u:=range (f.p u)
 A _:=zJ
 M _:=zJ
 act e:=(N.act e).restrict λ_ ⟨x,hx⟩=>⟨M.act e x,(f.C e x).trans (by rw[hx])⟩
def fE{M N:aa K V}(f:a6 M N):a6 (md f) N:=⟨λ_=>Submodule.subtype _,λ_ _=>rfl⟩
def jT{M N:aa K V}(f:a6 M N):a6 M (md f):=⟨λu=>(f.p u).rangeRestrict,λe x=>oq (f.C e x)⟩
structure kt {A B C:aa K V} (f:a6 A B) (g:a6 B C):Prop where
 inj:∀u,oM (f.p u)
 surj:∀u,oL (g.p u)
 exact:∀u,oK (f.p u) (g.p u)
lemma ce{M N:aa K V}(f:a6 M N):kt (mw f) (jT f):=⟨λ_=>Subtype.val_injective,λ_ ⟨_,x,hx⟩=>⟨x,oq hx⟩,λ_ x=>⟨λh=>⟨⟨x,z5 Subtype.val h⟩,rfl⟩,λ⟨y,hy⟩=>oq (hy▸y.2)⟩⟩
lemma kE{M N:aa K V}(f:a6 M N):kt (fE f) (jz f):=⟨λ_=>Subtype.val_injective,λ_=>oB _,λ_ y=>(nW _).trans ⟨λh=>⟨⟨y,h⟩,rfl⟩,λ⟨z,hz⟩=>hz▸z.2⟩⟩
def fX{A B C:aa K V}{f:a6 A B}{g:a6 B C}(h:kt f g)(s:a6 C B)(hs:g.comp s= .id C):aX (bo A C) B:=
 have j:∀u c,g.p u (s.p u c)=c:=
  λu c=>z5 (λk:a6 C C=>k.p u c) hs
 az ⟨λu=>(f.p u).coprod (s.p u),λe ⟨a,c⟩=>by
   change f.p _ (A.act e a)+s.p _ (C.act e c)=B.act e (f.p _ a+s.p _ c)
   rw[f.C,s.C,s5]⟩
  λu=>⟨λ⟨a,c⟩ ⟨a',c'⟩ he=>by
    have hc:c=c':=by
     have hg:g.p u (f.p u a+s.p u c)=g.p u (f.p u a'+s.p u c'):=
      z5 (g.p u) he
     rw[s5,s5,(h.exact u _).mpr ⟨a,rfl⟩,(h.exact u _).mpr ⟨a',rfl⟩,t8,t8,j,j] at hg;exact hg
    subst hc;exact zP (h.inj u (add_right_cancel he)) rfl,
   λb=>by
    obtain⟨a,ha⟩:=(h.exact u (b-s.p u (g.p u b))).mp (by rw[r4,j,sub_self])
    exact⟨(a,g.p u b),by
     change f.p u a+s.p u (g.p u b)=b;rw[ha,ox]⟩⟩
lemma kS {M N:aa K V} (f:a6 M N) (hM:ab M):ab (lU f):=
 λu=>by have:=hM u;exact(zJ:Module.Finite K (ker (f.p u)))
lemma kT {M N:aa K V} (f:a6 M N) (hM:ab M):ab (md f):=
 λu=>by have:=hM u;exact LinearMap.finiteDimensional_range (f.p u)
def cA(v:V)(X:QB K V):aa K V:=⟨λu=>X.S u v,λu=>X.A u v,λu=>X.M u v,λe=>X.L e v⟩
def kv(v:V){X Y:QB K V}(f:Hom X Y):a6 (cA v X) (cA v Y):=⟨λu=>f.p u v,λe x=>f.J e v x⟩
def fj(v:V){X Y:QB K V}(e:d0 X Y):aX (cA v X) (cA v Y):=⟨kv v e.hom,kv v e.inv,λu=>e.left_inv u v,λu=>e.right_inv u v⟩
def ag (M:aa K V):aa K (OppV V) where
 S a:=M.S a.val→ₗ[K]K
 A _:=zJ
 M _:=zJ
 act e:=LinearMap.lcomp K K (M.act e)
def dU{M N:aa K V}(f:a6 M N):a6 (ag N) (ag M):=⟨λa=>LinearMap.lcomp K K (f.p a.val),λe (α:_→ₗ[K]K)=>nM λx=>z5 α (f.C e x).symm⟩
def cL(X:aa K (OppV (OppV V))):aa K V:=⟨λu=>X.S ⟨⟨u⟩⟩,λu=>X.A ⟨⟨u⟩⟩,λu=>X.M ⟨⟨u⟩⟩,λe=>X.act e⟩
lemma fq {M:aa K V} (hM:ab M):ab (ag M):=
 λa=>by have:=hM a.val;exact(zJ:Module.Finite K (Module.Dual K (M.S a.val)))
def fN (M:aa K V) (hM:ab M):
  aX M (cL (ag (ag M))):=
 az ⟨λu=>by
  have:=hM u;exact(evalEquiv K (M.S u)).toLinearMap,
  λ_ _=>nM λ_=>rfl⟩
  λu=>by have:=hM u;exact(evalEquiv K (M.S u)).bijective
open scoped Classical in
def aB [zB V] (v:V):aa K V where
 S u:=zR u v->K
 A _:=zJ
 M _:=zJ
 act {W7 W8} e:=
  {toFun:=λf p=>∑W9:zR W8 v,if e.toPath.comp W9=p then f W9 else 0
   map_add':=λf g=>z1 λp=>by
    simp only[Pi.add_apply,<-x7]
    exact zC λ_ _=>by split_ifs <;> simp
   map_smul':=λc f=>z1 λp=>by
    simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,q8]
    exact zC λ_ _=>by split_ifs <;> simp}
def gP[zE V][zB V][zG V](v:V):aX (cA v (cz (K:=
   K) (V:=V))) (aB v):=
 ⟨⟨λ_=>LinearMap.id,λe _=>z1 λp=>
    zC λW9 _=>by
     by_cases h:e.toPath.comp W9=p
     · rw[t7 h,t7 h];rfl
     · rw[t6 h,t6 h]⟩,
  ⟨λ_=>LinearMap.id,λe _=>z1 λp=>
    zC λW9 _=>by
     by_cases h:e.toPath.comp W9=p
     · rw[t7 h,t7 h];rfl
     · rw[t6 h,t6 h]⟩,
  λ_ _=>rfl,λ_ _=>rfl⟩
open scoped Classical in
def dm{u v:V}(p:zR u v):zR u v->K:=
 λq=>if q=p then 1 else 0
lemma k5{u v:V}[zI (zR u v)](f:zR u v->K):f=∑q:zR u v,f q•dm (K:=
  K) q:=z1 λr=>by
 classical
 simp only[r9,Pi.smul_apply,dm,smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,mem_univ,if_true]
lemma e6[zB V]{a b v:V}(p:zR a b)(q:zR b v):(aB (K:=
  K) v).aP p (dm q)=dm (p.comp q):=by
 classical
 induction p with
 | nil=>
  exact((aB (K:=K) v).actPath_nil (dm q)).trans (z5 (dm (K:=K)) (q9 q).symm)
 | cons p e ih=>
  have he:(aB (K:=K) v).act e (dm q)=dm (e.toPath.comp q):=z1 λr=>by
   change (∑W9:zR _ v,if e.toPath.comp W9=r then dm (K:=K) q W9 else 0)=
    if r=e.toPath.comp q then 1 else 0
   rw[r8 q (λq' _ j=>by
     by_cases h:e.toPath.comp q'=r
     · rw[t7 h];exact t6 j
     · exact t6 h)
    (λh=>absurd (mem_univ _) h)]
   simp only[dm,if_true,eq_comm]
  have c:p.comp (e.toPath.comp q)=(p.cons e).comp q:=
   (Path.comp_assoc p e.toPath q).symm
  exact((aB (K:=K) v).actPath_cons p e (dm q)).trans ((z5 ((aB (K:=K) v).aP p) he).trans ((ih (e.toPath.comp q)).trans (z5 (dm (K:=K)) c)))
def bu [zB V]
  (v:V) (M:aa K V):a6 (aB v) M≃ₗ[K]M.S v where
 toFun φ:=φ.p v (dm .nil)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
 invFun m:=
  {p:=λu=>
    {toFun:=λf=>∑p:zR u v,f p•M.aP p m
     map_add':=λf g=>by
      change (∑p,(f p+g p)•M.aP p m)=_;simp only[add_smul,
       o1]
     map_smul':=λc f=>by
      change (∑p,(c*f p)•M.aP p m)=_
      simp only[mul_smul,RingHom.id_apply,Finset.smul_sum]}
   C:=λ{W7 W8} e f=>by
    classical
    change (∑p,(∑W9,if e.toPath.comp W9=p then f W9 else 0)•M.aP p m)=
     M.act e (∑W9,f W9•M.aP W9 m)
    simp only[Finset.sum_smul,s6,s7]
    rw[o8]
    refine zC λW9 _=>?_
    rw[r8 (e.toPath.comp W9)
     (λ_ _ h=>by rw[t6 h.symm,zero_smul])
     (λh=>absurd (mem_univ _) h),t7 rfl,aa.actPath_comp]
    change f W9•M.aP (Path.nil.cons e) (M.aP W9 m)=_;rw[M.actPath_cons,M.actPath_nil]}
 left_inv φ:=a6.ext<|z1 λu=>nM λf=>by
  classical
  have hf:f=∑p:zR u v,f p•(dm p:(aB v).S u):=k5 f
  refine Eq.trans ?_ (z5 (φ.p u) hf).symm
  refine Eq.trans ?_ (s6 (φ.p u) _ _).symm
  refine zC λp _=>Eq.trans ?_ (s7 (φ.p u) (f p) _).symm
  refine z5 (f p • ·) ?_
  rw[<-φ.comm_path p (dm .nil),e6,Path.comp_nil]
 right_inv m:=by
  classical
  simp only[LinearMap.coe_mk,AddHom.coe_mk,dm,ite_smul,one_smul,zero_smul,
   Finset.sum_ite_eq',mem_univ,if_true,aa.aP,nQ]
def cx (v:V):aa K V where
 S u:=zR v u->K
 A _:=zJ
 M _:=zJ
 act e:={toFun:=λf p=>f (p.cons e),map_add':=λ_ _=>rfl,map_smul':=λ_ _=>rfl}
def dW (M:aa K V) (v:V):
  a6 M (cx v)≃ₗ[K](M.S v→ₗ[K]K) where
 toFun φ:={toFun:=λm=>φ.p v m .nil,map_add':=λx y=>z9 (s5 (φ.p v) x y) .nil,map_smul':=λc x=>z9 (s7 (φ.p v) c x) .nil}
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
 invFun α:=
  {p:=λu=>
    {toFun:=λm p=>α (M.aP p m)
     map_add':=λx y=>z1 λp=>by simp only[s5];rfl
     map_smul':=λc x=>z1 λp=>by simp only[s7];rfl}
   C:=λe x=>z1 λp=>z5 α (M.actPath_cons p e x).symm}
 left_inv φ:=a6.ext<|z1 λu=>nM λm=>z1 λp=>by
  have h:=z9 (φ.comm_path p m) (.nil:zR v _)
  have hi:∀{a b:V}(q:zR a b) (g:(cx (K:=K) v).S b)
    (r:zR v a),(cx (K:=K) v).aP q g r=g (r.comp q):=by
   intro a b q;induction q with
   | nil=>intro g r;rw[aa.actPath_nil];rfl
   | cons q e ih=>intro g r;rw[aa.actPath_cons];exact ih ((cx v).act e g) r
  exact h.trans ((hi p (φ.p u m) .nil).trans (z5 (φ.p u m) (q9 p)))
 right_inv α:=nM λm=>z5 α (M.actPath_nil m)
lemma iH[zB V](v:V):ab (aB (K:=K) v):=λ_=>Module.Finite.pi
lemma jt[zD V](v:V):ab (cx (K:=K) v):=λ_=>Module.Finite.pi
def eX(P:aa K V):Prop:=∀{B C:aa K V}(g:a6 B C),(∀u,oL (g.p u))->∀ φ:a6 P C,∃ ψ:a6 P B,g.comp ψ=φ
def ji(I:aa K V):Prop:=∀{A B:aa K V}(f:a6 A B),(∀u,oM (f.p u))->∀ φ:a6 A I,∃ ψ:a6 B I,ψ.comp f=φ
lemma gq[zB V](v:V):eX (aB (K:=
  K) v):=λg hg φ=>by
 obtain⟨b,hb⟩:=hg v (bu v _ φ)
 refine⟨(bu v _).symm b,(bu v _).injective ?_⟩
 change g.p v ((bu v _ ((bu v _).symm b)))=_
 rw[(bu v _).apply_symm_apply,hb]
lemma mc(v:V):ji (cx (K:=K) v):=λf hf φ=>by
 obtain⟨r,hr⟩:=(f.p v).exists_leftInverse_of_injective (nz (hf v));refine⟨(dW _ v).symm ((dW _ v φ).comp r),(dW _ v).injective ?_⟩
 refine nM λx=>?_
 change dW _ v φ (r (aa.aP _ .nil (f.p v x)))=dW _ v φ x;exact z5 (dW _ v φ) ((z5 r (aa.actPath_nil _ (f.p v x))).trans (z7 hr x))
def hG [zB V]
  [∀a b:OppV V,zI (zR a b)] (v:V):
  aX (ag (cx (K:=K) v)) (aB (V:=OppV V) ⟨v⟩):=
 let k (a:OppV V):(ag (cx (K:=K) v)).S a→ₗ[K](aB (V:=OppV V) ⟨v⟩).S a:=
  ⟨⟨λ(α:(cx v).S a.1→ₗ[K]K) p=>α (dm (a7 p)),λ_ _=>rfl⟩,λ_ _=>rfl⟩
 az ⟨k,λ{a₁ a₂} e (α:(cx v).S a₂.1→ₗ[K]K)=>z1 λp=>by
    classical
    have hf:(λq:zR v a₂.1=>dm (K:=K) (a7 p) (q.cons e))=
      ∑r:zR a₂ ⟨v⟩,if e.toPath.comp r=p then dm (a7 r) else 0:=
     z1 λq=>by
      have hrc:al (q.cons e)=e.toPath.comp (al q):=by rw[al]
      have he:q.cons e=a7 p↔e.toPath.comp (al q)=p:=
       ⟨λh=>hrc.symm.trans ((z5 al h).trans (aA p)),
        λh=>by
          have h1:=z5 a7 h;rw[dk,ae,Quiver.Hom.toPath,a7,a7,Path.comp_nil] at h1
          exact h1⟩
      let ev:(cx (K:=K) v).S a₂.1 →+ K:=mk' (λf=>f q) λ_ _=>rfl
      refine Eq.trans ?_ (s6 ev _ univ).symm
      refine Eq.trans ?_ (aE (al q)
       (λr=>(if e.toPath.comp r=p then dm (a7 r)
         else (0:zR v a₂.1->K)) q) λr hr=>by
         by_cases hc:e.toPath.comp r=p
         · rw[t7 hc];exact t6 λg=>hr ((z5 al g).trans (aA r)).symm
         · rw[t6 hc];rfl).symm
      by_cases h:q.cons e=a7 p
      · rw[dm,t7 h,t7 (he.mp h),dm,ae,t7 rfl]
      · rw[dm,t6 h,t6 (mt he.mpr h)];rfl
    have hα:=(z5 α hf).trans (s6 α _ univ)
    exact hα.trans (zC λr _=>by
     by_cases hc:e.toPath.comp r=p
     · rw[t7 hc,t7 hc];rfl
     · rw[t6 hc,t6 hc];exact α.map_zero)⟩
  λa=>⟨λ(α β:(cx v).S a.1→ₗ[K]K) h=>nM λf=>by
     rw[k5 (K:=K) f]
     refine(s6 α _ univ).trans (Eq.trans ?_ (s6 β _ univ).symm)
     exact zC λq _=>(α.map_smul (f q) _).trans<|
      (z5 (f q • ·) (by
       rw[<-ae q];exact z9 h (al q))).trans
      (β.map_smul (f q) _).symm,
    λg=>by
     classical exact⟨⟨⟨λf:(cx v).S a.1=>∑q,f q*g (al q),
     λf1 w=>(zC λq _=>add_mul (f1 q) (w q) _).trans o1⟩,
     λc f=>(zC λq _=>mul_assoc c (f q) _).trans
      (o6 ..).symm⟩,z1 λp=>
      (aE (a7 p) (λq=>dm (K:=K) (a7 p) q*g (al q))
       λq j=>by rw[dm,t6 j,zero_mul]).trans
        (by rw[dm,t7 rfl,one_mul,aA])⟩⟩
abbrev iv(M N:aa K V):Type 1:=∀u:V,M.S u→ₗ[K]N.S u
abbrev fR(M N:aa K V):Type 1:=∀a:oX V,M.S a.2.1→ₗ[K]N.S a.1
def fi (M N:aa K V):iv M N→ₗ[K]fR M N where
 toFun φ a:=(N.act a.2.2).comp (φ a.2.1)-(φ a.1).comp (M.act a.2.2)
 map_add' _ _:=z1 λ_=>nM λ_=>by
  simp only[Pi.add_apply,LinearMap.sub_apply,x9,LinearMap.add_apply,
   s5];abel
 map_smul' _ _:=z1 λ_=>nM λ_=>by
  simp only[Pi.smul_apply,LinearMap.sub_apply,x9,LinearMap.smul_apply,
   s7,RingHom.id_apply,smul_sub]
abbrev b9(M N:aa K V):Type 1:=fR M N⧸range (fi M N)
def ex (M N:aa K V):a6 M N≃ₗ[K]ker (fi M N) where
 toFun f:=⟨f.p,z1 λa=>nM λx=>nK (f.C a.2.2 x).symm⟩
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
 invFun φ:=⟨φ.1,λ{W7 W8} e x=>
  (nJ (z7 (z9 φ.2 ⟨W7,W8,e⟩) x)).symm⟩
 left_inv _:=rfl
 right_inv _:=rfl
def eW {M M' N N':aa K V} (f:a6 M' M) (g:a6 N N'):
  a6 M N→ₗ[K]a6 M' N' where
 toFun φ:=(g.comp φ).comp f
 map_add' _ _:=a6.ext<|z1 λu=>nM λ_=>s5 (g.p u) _ _
 map_smul' _ _:=a6.ext<|z1 λu=>nM λ_=>s7 (g.p u) _ _
def c7{M M' N N':aa K V}(f:a6 M' M)(g:a6 N N'):b9 M N→ₗ[K]b9 M' N':=
 mapQ _ _
  {toFun:=λψ a=>(g.p a.1).comp ((ψ a).comp (f.p a.2.1)),map_add':=λ_ _=>z1 λa=>nM λ_=>s5 (g.p a.1) _ _,map_smul':=λ_ _=>z1 λa=>nM λ_=>s7 (g.p a.1) _ _}
  λ_ ⟨φ,hφ⟩=>⟨λu=>(g.p u).comp ((φ u).comp (f.p u)),by
   subst hφ;ext a x
   simp only[fi,LinearMap.coe_mk,AddHom.coe_mk,x9,nR,r4,g.C,f.C]⟩
def aT{M M' N N':aa K V}(eM:aX M M')(eN:aX N N'):a6 M N≃ₗ[K]a6 M' N':=
 {eW eM.inv eN.hom with
  invFun:=eW eM.hom eN.inv,
  left_inv:=λφ=>a6.ext<|z1 λu=>nM λx=>by
   change eN.inv.p u (eN.hom.p u (φ.p u (eM.inv.p u (eM.hom.p u x))))=_
   rw[eN.left_inv,eM.left_inv],
  right_inv:=λφ=>a6.ext<|z1 λu=>nM λx=>by
   change eN.hom.p u (eN.inv.p u (φ.p u (eM.hom.p u (eM.inv.p u x))))=_
   rw[eN.right_inv,eM.right_inv]}
def bO{M M' N N':aa K V}(eM:aX M M')(eN:aX N N'):b9 M N≃ₗ[K]b9 M' N':=
 {c7 eM.inv eN.hom with
  invFun:=c7 eM.hom eN.inv,
  left_inv:=λz=>by
   obtain⟨ψ,rfl⟩:=oB _ z;refine z5 (zK _) (z1 λa=>nM λx=>?_)
   change eN.inv.p _ (eN.hom.p _ (ψ a (eM.inv.p _ (eM.hom.p _ x))))=ψ a x
   rw[eN.left_inv,eM.left_inv],
  right_inv:=λz=>by
   obtain⟨ψ,rfl⟩:=oB _ z;refine z5 (zK _) (z1 λa=>nM λx=>?_)
   change eN.hom.p _ (eN.inv.p _ (ψ a (eM.hom.p _ (eM.inv.p _ x))))=ψ a x
   rw[eN.right_inv,eM.right_inv]}
lemma gB [Finite V]{M N:aa K V} (hM:ab M) (c:ab N):
  zF K (a6 M N):=by
 have:=λu=>(have:=hM u;have:=c u;zJ:
  zF K (M.S u→ₗ[K]N.S u))
 exact(ex M N).symm.finiteDimensional
lemma fp [Finite V][∀u v:V,Finite (u⟶v)]{M N:aa K V}
  (hM:ab M) (c:ab N):zF K (b9 M N):=by
 have:=p5 V;have:=
  λa b:V=>p5 (a⟶b);have:Finite (oX V):=zJ
 have:=λa:oX V=>(have:=hM a.2.1;have:=c a.1;zJ:
  zF K (M.S a.2.1→ₗ[K]N.S a.1))
 exact Module.Finite.quotient K _
lemma ee {M N:aa K V} (h:b4 M):Subsingleton (a6 M N):=
 ⟨λ_ _=>a6.ext<|z1 λu=>nM λx=>by
  have:=h u;rw[Subsingleton.elim x 0,t5,t5]⟩
lemma ku{U W:Type 1}[y0 U][t4 K U][y0 W][t4 K W]{g:U→ₗ[K]W}(hg:oL g):∃s:W→ₗ[K]U,g.comp s=LinearMap.id:=g.exists_rightInverse_of_surjective (nB hg)
lemma mH{U W:Type 1}[y0 U][t4 K U][y0 W][t4 K W]{f:U→ₗ[K]W}(hf:oM f):∃r:W→ₗ[K]U,r.comp f=LinearMap.id:=f.exists_leftInverse_of_injective (nz hf)
lemma dZ{A0 B0 C0 A1 B1 C1:Type 1}[y0 A0][t4 K A0][y0 B0][t4 K B0][y0 C0][t4 K C0][y0 A1][t4 K A1][y0 B1][t4 K B1][y0 C1][t4 K C1](dA:A0→ₗ[K]A1)(dB:B0→ₗ[K]B1)(e:C0→ₗ[K]C1)(i0:A0→ₗ[K]B0)(p0:B0→ₗ[K]C0)(i1:A1→ₗ[K]B1)(p1:B1→ₗ[K]C1)(w:oM i1)(hp0:oL p0)(hp1:oL p1)(hx0:oK i0 p0)(hx1:oK i1 p1)(hci:∀x,dB (i0 x)=i1 (dA x))(hcp:∀x,e (p0 x)=p1 (dB x)):∃ δ:ker e→ₗ[K](A1⧸range dA),(∀(c:ker e) b a1,p0 b=c.1->i1 a1=dB b->δ c=zK _ a1)/\ oK (i0.restrict (p:=
   ker dA) (q:=ker dB)
     λx (h:dA x=0)=>(hci x).trans (h.symm▸t5 i1))
    (p0.restrict (p:=ker dB) (q:=ker e) λx (h:dB x=0)=>(hcp x).trans (h.symm▸t5 p1))/\
   oK (p0.restrict (p:=ker dB) (q:=ker e) λx (h:dB x=0)=>(hcp x).trans (h.symm▸t5 p1)) δ/\
   oK δ (mapQ (range dA) (range dB) i1 λ_ h=>
    let⟨a,ha⟩:=nv h
    nw ⟨i0 a,(hci a).trans (z5 i1 ha)⟩)/\
   oK (mapQ (range dA) (range dB) i1 λ_ h=>
     let⟨a,ha⟩:=nv h
     nw ⟨i0 a,(hci a).trans (z5 i1 ha)⟩)
    (mapQ (range dB) (range e) p1 λ_ h=>
     let⟨b,hb⟩:=nv h
     nw ⟨p0 b,(hcp b).trans (z5 p1 hb)⟩)/\
   oL (mapQ (range dB) (range e) p1
    λ_ h=>let⟨b,hb⟩:=nv h
     nw ⟨p0 b,(hcp b).trans (z5 p1 hb)⟩):=by
 have lf:∀(c:ker e) b,p0 b=c.1->∃a,i1 a=dB b:=
  λc b hb=>(hx1 _).mp ((hcp b).symm.trans (hb▸c.2))
 let F (c:ker e):A1⧸range dA:=
  Submodule.Quotient.mk (lf c _ (hp0 c.1).choose_spec).choose
 have hδ:∀c b a,p0 b=c.1->i1 a=dB b->F c=zK _ a:=λc b a hb ha=>by
  let b1:=(hp0 c.1).choose;have k:p0 b1=c.1:=(hp0 c.1).choose_spec
  let a0:=(lf c b1 k).choose;have ad:i1 a0=dB b1:=(lf c b1 k).choose_spec
  obtain⟨x,hx⟩:=(hx0 (b-b1)).mp (by rw[r4,hb,k,sub_self])
  exact(nX _).mpr<|nw ⟨-x,w (by
   change i1 (dA (-x))=i1 (a0-a)
   rw[dA.map_neg,i1.map_neg,<-hci,hx,r4,<-ad,<-ha,neg_sub,i1.map_sub])⟩
 exact⟨⟨⟨F,λc d=>by
   obtain⟨b,hb⟩:=hp0 c.1;obtain⟨b',hb'⟩:=hp0 d.1
   obtain⟨a,ha⟩:=lf c b hb;obtain⟨a',ha'⟩:=lf d b' hb'
   rw[hδ (c+d) (b+b') (a+a') (by simp[hb,hb']) (by simp[ha,ha']),hδ c b a hb ha,hδ d b' a' hb' ha',s5]⟩,
  λr c=>by
   obtain⟨b,hb⟩:=hp0 c.1;obtain⟨a,ha⟩:=lf c b hb
   exact(hδ (r•c) (r•b) (r•a) (by simp[hb]) (by simp[ha])).trans ((s7 _ r a).trans (z5 (r • ·) (hδ c b a hb ha).symm))⟩,
  hδ,λb=>⟨λh=>let⟨a,ha⟩:=(hx0 b.1).mp (z5 Subtype.val h)
    ⟨⟨a,w ((hci a).symm.trans ((z5 dB ha).trans (b.2.trans (t5 i1).symm)))⟩,oq ha⟩,
   λ⟨a,ha⟩=>oq ((hx0 b.1).mpr ⟨a.1,z5 Subtype.val ha⟩)⟩,
  λc=>⟨λhc=>by
    obtain⟨b,hb⟩:=hp0 c.1;obtain⟨a1,j⟩:=lf c b hb
    obtain⟨a0,rfl⟩:=nv ((nW _).mp ((hδ c b a1 hb j).symm.trans hc))
    exact⟨⟨b-i0 a0,by change dB (b-i0 a0)=0;rw[r4,hci,j,sub_self]⟩,
     oq (by change p0 _=c.1;simp[hb,hx0.apply_apply_eq_zero])⟩,
   λ⟨b,hb⟩=>hb▸hδ _ b.1 0 rfl ((t5 i1).trans b.2.symm)⟩,
  nZ λa1=>⟨λhz=>
    let⟨b,hb⟩:=(nW _).mp hz
    ⟨⟨p0 b,(hcp b).trans (hb▸hx1.apply_apply_eq_zero a1)⟩,hδ _ b a1 rfl hb.symm⟩,
   λ⟨c,hc⟩=>by
    obtain⟨b,hb⟩:=hp0 c.1;obtain⟨a,ha⟩:=lf c b hb
    exact hc▸(z5 _ (hδ c b a hb ha)).trans ((nW _).mpr (nw ⟨b,ha.symm⟩))⟩,
  nZ λb1=>⟨λhz=>by
    obtain⟨c0,a3⟩:=nv ((nW _).mp hz);obtain⟨k,rfl⟩:=hp0 c0
    obtain⟨a1,j⟩:=(hx1 (b1-dB k)).mp (by rw[r4,<-hcp,a3,sub_self])
    exact⟨Submodule.Quotient.mk a1,(nX _).mpr (nw ⟨-k,by rw[r3,j];abel⟩)⟩,
   by
      rintro⟨q,hq⟩;rw[<-hq];refine Quotient.inductionOn' q λa1=>
      (nW _).mpr (nw ⟨0,(t5 e).trans (hx1.apply_apply_eq_zero a1).symm⟩)⟩,
  nZ λc1=>let⟨b1,h⟩:=hp1 c1;⟨Submodule.Quotient.mk b1,z5 (zK _) h⟩⟩
lemma bk(M:aa K V){A B C:aa K V}{f:a6 A B}{g:a6 B C}(h:kt f g):∃ δ:a6 M C→ₗ[K]b9 M A,(∀(φ:a6 M C)(b:iv M B) (a1:fR M A),(∀u,(g.p u).comp (b u)=φ.p u)->(∀a,(f.p a.1).comp (a1 a)=fi M B b a)->δ φ=zK _ a1)/\ oM (eW (.id M) f)/\ oK (eW (.id M) f) (eW (.id M) g)/\ oK (eW (.id M) g) δ/\oK δ (c7 (.id M) f)/\ oK (c7 (.id M) f) (c7 (.id M) g)/\ oL (c7 (.id M) g):=by
 choose sc hsc using λv=>ku (h.surj v);choose rt hrt using λv=>mH (h.inj v)
 let p0 {X Y:aa K V} (k:a6 X Y):iv M X→ₗ[K]iv M Y:=
  ⟨⟨λφ v=>k.p v ∘ₗ φ v,λ_ _=>z1 λ_=>LinearMap.comp_add ..⟩,λc φ=>z1 λ_=>nM λx=>(k.p _).map_smul c (φ _ x)⟩
 let p1 {X Y:aa K V} (k:a6 X Y):fR M X→ₗ[K]fR M Y:=
  ⟨⟨λφ a=>k.p a.1 ∘ₗ φ a,λ_ _=>z1 λ_=>LinearMap.comp_add ..⟩,λc φ=>z1 λa=>nM λx=>(k.p a.1).map_smul c (φ a x)⟩
 have j {u w} (φ:M.S u→ₗ[K]B.S w) (h0:g.p w ∘ₗ φ=0):
   f.p w ∘ₗ rt w ∘ₗ φ=φ:=nM λx=>by
  obtain⟨a,ha⟩:=(h.exact w _).mp (z7 h0 x)
  change f.p w (rt w (φ x))=φ x;rw[<-ha]
  exact z5 (f.p w) (z7 (hrt w) a)
 obtain⟨δ,hδ,x1,x2,x3,x4,sj⟩:=dZ (fi M A) (fi M B) (fi M C)
  (p0 f) (p0 g) (p1 f) (p1 g)
  (λ_ _ e=>z1 λa=>nM λx=>h.inj a.1 (z7 (z9 e a) x))
  (λφ=>⟨λv=>sc v ∘ₗ φ v,z1 λv=>nM λx=>z7 (hsc v) (φ v x)⟩)
  (λφ=>⟨λa=>sc a.1 ∘ₗ φ a,z1 λa=>nM λx=>z7 (hsc a.1) (φ a x)⟩)
  (λφ=>⟨λh0=>⟨λv=>rt v ∘ₗ φ v,z1 λv=>j (φ v) (z9 h0 v)⟩,
   λ⟨_,e⟩=>e▸z1 λv=>nM λ_=>(h.exact v).apply_apply_eq_zero _⟩)
  (λφ=>⟨λh0=>⟨λa=>rt a.1 ∘ₗ φ a,z1 λa=>j (φ a) (z9 h0 a)⟩,
   λ⟨_,e⟩=>e▸z1 λa=>nM λ_=>
    (h.exact a.1).apply_apply_eq_zero _⟩)
  (λφ=>z1 λa=>nM λx=>(((f.p a.1).map_sub (A.act a.2.2 (φ a.2.1 x)) (φ a.1 (M.act a.2.2 x))).trans (z5 (· - f.p a.1 (φ a.1 (M.act a.2.2 x))) (f.C a.2.2 (φ a.2.1 x)))).symm)
  (λφ=>z1 λa=>nM λx=>(((g.p a.1).map_sub (B.act a.2.2 (φ a.2.1 x)) (φ a.1 (M.act a.2.2 x))).trans (z5 (· - g.p a.1 (φ a.1 (M.act a.2.2 x))) (g.C a.2.2 (φ a.2.1 x)))).symm)
 let eK X:=ex M X
 exact⟨δ ∘ₗ (eK C).toLinearMap,λφ b a hb ha=>hδ (eK C φ) b a (funext hb) (funext ha),
  λ_ _ e=>a6.ext<|z1 λu=>nM λx=>h.inj u (z5 (·.p u x) e),
  λφ=>⟨λe=>let⟨a,ha⟩:=(x1 (eK B φ)).mp (oq<|z5 a6.p e)
    ⟨(eK A).symm a,a6.ext (z5 Subtype.val ha)⟩,
   λ⟨_,e⟩=>e▸a6.ext (z1 λ_=>nM λ_=>(h.exact _).apply_apply_eq_zero _)⟩,
  λφ=>⟨λe=>let⟨b,hb⟩:=(x2 (eK C φ)).mp e;⟨(eK B).symm b,a6.ext (z5 Subtype.val hb)⟩,
   λ⟨b,e⟩=>e▸x2.apply_apply_eq_zero (eK B b)⟩,
  λz=>(x3 z).trans (eK C).symm.exists_congr_left,x4,sj⟩
lemma ak {A B C:aa K V}{f:a6 A B}{g:a6 B C}
  (h:kt f g) (N:aa K V):
  ∃ δ:a6 A N→ₗ[K]b9 C N,
   oM (eW g (.id N))/\oK (eW g (.id N)) (eW f (.id N))/\
   oK (eW f (.id N)) δ/\oK δ (c7 g (.id N))/\
   oK (c7 g (.id N)) (c7 f (.id N))/\
   oL (c7 f (.id N)):=by
 choose s hs using λv=>ku (h.surj v)
 choose r hr using λv=>mH (h.inj v)
 let pR0 {X Y:aa K V} (k:a6 X Y):iv Y N→ₗ[K]iv X N:=
  ⟨⟨λφ u=>φ u ∘ₗ k.p u,λ_ _=>rfl⟩,λ_ _=>rfl⟩
 let pR1 {X Y:aa K V} (k:a6 X Y):fR Y N→ₗ[K]fR X N:=
  ⟨⟨λφ a=>φ a ∘ₗ k.p a.2.1,λ_ _=>rfl⟩,λ_ _=>rfl⟩
 have j {v w} (θ:B.S v→ₗ[K]N.S w) (h0:∀a,θ (f.p v a)=0) (b):
   θ (s v (g.p v b))=θ b:=by
  obtain⟨a,ha⟩:=(h.exact v (b-s v (g.p v b))).mp
   ((r4 (g.p v) ..).trans<|nK (z7 (hs v) (g.p v b)).symm)
  exact(nJ<|(r4 θ ..).symm.trans (ha▸h0 a)).symm
 obtain⟨δ,_,x1,x2,x3,x4,sj⟩:=dZ (fi C N) (fi B N) (fi A N)
  (pR0 g) (pR0 f) (pR1 g) (pR1 f)
  (λ_ _ e=>z1 λa=>nM λc=>
   let⟨b,hb⟩:=h.surj a.2.1 c;hb▸z7 (z9 e a) b)
  (λφ=>⟨λu=>φ u ∘ₗ r u,z1 λu=>nM λx=>z5 (φ u) (z7 (hr u) x)⟩)
  (λφ=>⟨λa=>φ a ∘ₗ r a.2.1,z1 λa=>nM λx=>z5 (φ a) (z7 (hr a.2.1) x)⟩)
  (λφ=>⟨λh0=>⟨λu=>φ u ∘ₗ s u,z1 λu=>nM λb=>
    j (φ u) (z7 (z9 h0 u)) b⟩,
   λ⟨ψ,e⟩=>e▸z1 λu=>nM λx=>
    (z5 (ψ u) ((h.exact u).apply_apply_eq_zero x)).trans (ψ u).map_zero⟩)
  (λφ=>⟨λh0=>⟨λa=>φ a ∘ₗ s a.2.1,z1 λa=>nM λb=>
    j (φ a) (z7 (z9 h0 a)) b⟩,
   λ⟨ψ,e⟩=>e▸z1 λa=>nM λx=>
    (z5 (ψ a) ((h.exact a.2.1).apply_apply_eq_zero x)).trans (ψ a).map_zero⟩)
  (λφ=>z1 λa=>nM λx=>z5 (N.act a.2.2 (φ a.2.1 (g.p a.2.1 x)) - ·) (z5 (φ a.1) (g.C a.2.2 x)))
  (λφ=>z1 λa=>nM λx=>z5 (N.act a.2.2 (φ a.2.1 (f.p a.2.1 x)) - ·) (z5 (φ a.1) (f.C a.2.2 x)))
 let eK X:=ex X N
 exact⟨δ ∘ₗ (eK A).toLinearMap,
  λ_ _ e=>a6.ext<|z1 λu=>nM λc=>
   let⟨b,hb⟩:=h.surj u c;hb▸z5 (·.p u b) e,
  λφ=>⟨λe=>let⟨c,hc⟩:=(x1 (eK B φ)).mp (oq<|z5 a6.p e)
    ⟨(eK C).symm c,a6.ext (z5 Subtype.val hc)⟩,
   λ⟨ψ,e⟩=>e▸a6.ext (z1 λu=>nM λx=>
    (z5 (ψ.p u) ((h.exact u).apply_apply_eq_zero x)).trans (ψ.p u).map_zero)⟩,
  λφ=>⟨λe=>let⟨b,hb⟩:=(x2 (eK A φ)).mp e;⟨(eK B).symm b,a6.ext (z5 Subtype.val hb)⟩,
   λ⟨b,e⟩=>e▸x2.apply_apply_eq_zero (eK B b)⟩,
  λz=>(x3 z).trans (eK A).symm.exists_congr_left,x4,sj⟩
lemma bA {P:aa K V} (hP:eX P) (N:aa K V):
  Subsingleton (b9 P N):=by
 refine Submodule.Quotient.subsingleton_iff.mpr (nB λψ=>?_)
 let E:aa K V:=
  {S:=λu=>N.S u×P.S u,A:=λ_=>zJ,M:=λ_=>zJ
   act:=λ{W7 W8} e=>
    {toFun:=λx=>(N.act e x.1-ψ ⟨W7,W8,e⟩ x.2,P.act e x.2),map_add':=λ⟨a₁,b1⟩ ⟨a₂,b2⟩=>zP
      (by
       change N.act e (a₁+a₂)-ψ ⟨W7,W8,e⟩ (b1+b2)=(N.act e a₁-ψ ⟨W7,W8,e⟩ b1)+(N.act e a₂-ψ ⟨W7,W8,e⟩ b2)
       rw[s5,s5];abel) (s5 _ b1 b2),
     map_smul':=λc ⟨a,b⟩=>zP
      (by
       change N.act e (c•a)-ψ ⟨W7,W8,e⟩ (c•b)=c•(N.act e a-ψ ⟨W7,W8,e⟩ b)
       rw[s7,s7,smul_sub]) (s7 _ c b)}}
 obtain⟨s,hs⟩:=hP (⟨λu=>LinearMap.snd K (N.S u) (P.S u),λ_ _=>rfl⟩: a6 E P) (λ_ p=>⟨(0,p),rfl⟩) (.id P)
 have hs2:∀u p,(s.p u p).2=p:=λu p=>z5 (λk:a6 P P=>k.p u p) hs
 refine⟨λu=>(LinearMap.fst K (N.S u) (P.S u)).comp (s.p u),?_⟩
 ext ⟨W7,W8,e⟩ p
 have hc:=z5 Prod.fst (s.C e p)
 simp only[E,LinearMap.coe_mk,AddHom.coe_mk,hs2] at hc
 simp only[fi,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sub_apply,x9,LinearMap.fst_apply,hc];abel
lemma c5 {I:aa K V} (w:ji I) (M:aa K V):
  Subsingleton (b9 M I):=by
 refine Submodule.Quotient.subsingleton_iff.mpr (nB λψ=>?_)
 let E:aa K V:=
  {S:=λu=>I.S u×M.S u,A:=λ_=>zJ,M:=λ_=>zJ
   act:=λ{W7 W8} e=>
    {toFun:=λx=>(I.act e x.1+ψ ⟨W7,W8,e⟩ x.2,M.act e x.2),map_add':=λ⟨a₁,b1⟩ ⟨a₂,b2⟩=>zP
      (by
       change I.act e (a₁+a₂)+ψ ⟨W7,W8,e⟩ (b1+b2)=(I.act e a₁+ψ ⟨W7,W8,e⟩ b1)+(I.act e a₂+ψ ⟨W7,W8,e⟩ b2)
       rw[s5,s5];abel) (s5 _ b1 b2),
     map_smul':=λc ⟨a,b⟩=>zP
      (by
       change I.act e (c•a)+ψ ⟨W7,W8,e⟩ (c•b)=c•(I.act e a+ψ ⟨W7,W8,e⟩ b)
       rw[s7,s7,smul_add]) (s7 _ c b)}}
 obtain⟨r,hr⟩:=w (⟨λu=>LinearMap.inl K (I.S u) (M.S u),
  λ{W7 W8} e x=>zP
   (by change I.act e x=I.act e x+ψ ⟨W7,W8,e⟩ 0;rw[t5,t9])
    (t5 (M.act e)).symm⟩:a6 I E)
  (λ_ _ _ h=>z5 Prod.fst h) (.id I)
 have j:∀u y,r.p u (y,0)=y:=λu y=>z5 (λk:a6 I I=>k.p u y) hr
 refine⟨λu=>(r.p u).comp (LinearMap.inr K (I.S u) (M.S u)),?_⟩
 ext ⟨W7,W8,e⟩ m
 have hc:=r.C e ((0,m):I.S W8×M.S W8)
 change I.act e (r.p W8 (0,m))-r.p W7 (0,M.act e m)=ψ ⟨W7,W8,e⟩ m
 rw[<-hc];change r.p W7 (I.act e 0+ψ ⟨W7,W8,e⟩ m,M.act e m)-_=_
 have:((I.act e 0+ψ ⟨W7,W8,e⟩ m,M.act e m):I.S W7×M.S W7)=
   (ψ ⟨W7,W8,e⟩ m,0)+(0,M.act e m):=by simp
 rw[this,s5,j,ov]
lemma dx{A B:aa K V}(f:a6 A B)(hf:∀u,oM (f.p u)):kt f (jz f):=⟨hf,λ_=>oB _,λ_ _=>(nW _).trans LinearMap.mem_range⟩
lemma ia{A B:aa K V}(g:a6 A B)(hg:∀u,oL (g.p u)):kt (mw g) g:=⟨λ_=>Subtype.val_injective,hg,λ_ a=>⟨λh=>⟨⟨a,h⟩,rfl⟩,λ⟨x,hx⟩=>hx▸x.2⟩⟩
lemma ko [zI V][zA V]
  {X P:aa K V} (hP:eX P) (f:a6 X P) (hf:∀u,oM (f.p u)):
  eX X:=λg hg φ=>
 have:=bA hP (lU g)
 have hX:=(ak (dx f hf) (lU g)).choose_spec.2.2.2.2.2.subsingleton
 ((bk X (ia g hg)).choose_spec.2.2.2.1 φ).mp (hX.elim _ 0)
lemma ln [zI V][zA V]
  {I Q:aa K V} (c:ji I) (g:a6 I Q) (hg:∀u,oL (g.p u)):
  ji Q:=λf hf φ=>
 have:=c5 c (kZ f)
 have hQ:=(bk (kZ f) (ia g hg)).choose_spec.2.2.2.2.2.2.subsingleton
 ((ak (dx f hf) Q).choose_spec.2.2.1 φ).mp (hQ.elim _ 0)
lemma jp{ι:Type 1}(t:ι->V)(E:ι->Type 1)[∀i,y0 (E i)][∀i,t4 K (E i)]:ji (K:=
  K) ⟨λu=>∀i,zR (t i) u->E i,λ_=>zJ,
   λ_=>zJ,λe=>⟨⟨λf i p=>f i (p.cons e),λ_ _=>rfl⟩,
    λ_ _=>rfl⟩⟩:=λ{A B} f hf φ=>by
 choose r hr using λu=>(f.p u).exists_leftInverse_of_injective (nz (hf u))
 refine⟨⟨λu=>⟨⟨λy i p=>φ.p (t i) (r (t i) (B.aP p y)) i .nil,
  λ_ _=>z2 λ_ _=>by simp only[s5];rfl⟩,
  λ_ _=>z2 λ_ _=>by simp only[s7];rfl⟩,
  λe y=>z2 λi p=>by
   change φ.p (t i) (r (t i) (B.aP p (B.act e y))) i .nil=φ.p (t i) (r (t i) (B.aP (p.cons e) y)) i .nil
   rw[B.actPath_cons]⟩,
  a6.ext<|z1 λu=>nM λx=>z2 λi p=>?_⟩
 have c:r (t i) (f.p (t i) (A.aP p x))=A.aP p x:=
  z7 (hr (t i)) (A.aP p x)
 change φ.p (t i) (r (t i) (B.aP p (f.p u x))) i .nil=φ.p u x i p
 rw[<-f.comm_path,c,φ.comm_path]
 let I:aa K V:=⟨λw=>∀j,zR (t j) w->E j,λ_=>zJ,
  λ_=>zJ,λe=>⟨⟨λf j s=>f j (s.cons e),λ_ _=>rfl⟩,λ_ _=>rfl⟩⟩
 have hC:∀{a b}(q:zR a b) (g:I.S b) (s:zR (t i) a),
   I.aP q g i s=g i (s.comp q):=λq=>by
  induction q with
  | nil=>exact λg s=>by rw[I.actPath_nil];rfl
  | cons q e ih=>exact λg s=>by rw[I.actPath_cons];exact ih (I.act e g) s
 exact(hC p (φ.p u x) .nil).trans (z5 (φ.p u x i) p.nil_comp)
def aY {U W:Type 1}[y0 U][t4 K U]
  [y0 W][t4 K W] (_:zF K W):
  (U→ₗ[K]W)≃ₗ[K]((W→ₗ[K]K)→ₗ[K](U→ₗ[K]K)) where
 toFun f:=LinearMap.lcomp K K f
 map_add' f g:=nM λβ=>nM λx=>β.map_add (f x) (g x)
 map_smul' c f:=nM λβ=>nM λx=>β.map_smul c (f x)
 invFun g:=(evalEquiv K W).symm.toLinearMap.comp
  ((LinearMap.lcomp K K g).comp (Module.Dual.eval K U))
 left_inv _:=nM λ_=>(evalEquiv K W).injective<|nM λβ=>
  z7 ((evalEquiv K W).apply_symm_apply _) β
 right_inv g:=nM λβ=>nM λu=>
  z7 ((evalEquiv K W).apply_symm_apply
   ((LinearMap.lcomp K K g) (Module.Dual.eval K U u))) β
def gs {M N:aa K V} (hN:ab N):
  a6 M N≃ₗ[K]a6 (ag N) (ag M) where
 toFun:=dU
 map_add' f g:=a6.ext<|z1 λa=>nM λ(β:_→ₗ[K]K)=>
  nM λx=>β.map_add (f.p a.val x) (g.p a.val x)
 map_smul' c f:=a6.ext<|z1 λa=>nM λ(β:_→ₗ[K]K)=>
  nM λx=>β.map_smul c (f.p a.val x)
 invFun φ:=
  {p:=λu=>(aY (hN u)).symm (φ.p ⟨u⟩)
   C:=λ{W7 W8} e x=>by
    have:=hN W7;have:=hN W8
    refine(evalEquiv K (N.S W7)).injective (nM λβ=>?_)
    have h1:∀(w:V) [zF K (N.S w)]
      (y:M.S w) (γ:N.S w→ₗ[K]K),
      evalEquiv K (N.S w) ((aY (hN w)).symm (φ.p ⟨w⟩) y) γ=
       (let α:M.S w→ₗ[K]K:=φ.p ⟨w⟩ γ;α y):=λw _ y γ=>by
     have:=(evalEquiv K (N.S w)).apply_symm_apply
      ((LinearMap.lcomp K K (φ.p ⟨w⟩)) (Module.Dual.eval K (M.S w) y))
     exact z5 (λk:(N.S w→ₗ[K]K)→ₗ[K]K=>k γ) this
    have h2:(let α:M.S W8→ₗ[K]K:=φ.p ⟨W8⟩ (β.comp (N.act e));α x)=
      evalEquiv K (N.S W7)
       (N.act e ((aY (hN W8)).symm (φ.p ⟨W8⟩) x)) β:=
     (h1 W8 x (β.comp (N.act e))).symm
    have hc:(let α:M.S W7→ₗ[K]K:=φ.p ⟨W7⟩ β;α (M.act e x))=
      (let α:M.S W8→ₗ[K]K:=φ.p ⟨W8⟩ (β.comp (N.act e));α x):=
     (z7 (φ.C e β) x).symm
    exact(h1 W7 (M.act e x) β).trans (hc.trans h2)}
 left_inv f:=a6.ext<|z1 λu=>(aY (hN u)).symm_apply_apply (f.p u)
 right_inv φ:=a6.ext<|z1 λ⟨u⟩=>(aY (hN u)).apply_symm_apply (φ.p ⟨u⟩)
def ds {M N:aa K V} (hN:ab N):
  b9 M N≃ₗ[K]b9 (ag N) (ag M):=by
 let e1:fR M N≃ₗ[K]fR (ag N) (ag M):=
  {toFun:=λψ a=>-aY (hN a.2.1.val) (ψ ⟨a.2.1.val,a.1.val,a.2.2⟩),
    map_add':=λψ₁ ψ₂=>z1 λ⟨⟨W7⟩,⟨W8⟩,e⟩=>by
     change -aY (hN W8) (ψ₁ ⟨W8,W7,e⟩+ψ₂ ⟨W8,W7,e⟩)= -aY (hN W8) (ψ₁ ⟨W8,W7,e⟩) + -aY (hN W8) (ψ₂ ⟨W8,W7,e⟩)
     exact nM λx=>by dsimp;rw[map_add,LinearMap.add_apply,neg_add],
    map_smul':=λc ψ=>z1 λ⟨⟨W7⟩,⟨W8⟩,e⟩=>by
     change -aY (hN W8) (c•ψ ⟨W8,W7,e⟩)=c•-aY (hN W8) (ψ ⟨W8,W7,e⟩)
     exact nM λx=>by dsimp;rw[map_smul,LinearMap.smul_apply,smul_neg],
    invFun:=λψ a=>-(aY (hN a.1)).symm (ψ ⟨⟨a.2.1⟩,⟨a.1⟩,a.2.2⟩),
    left_inv:=λψ=>z1 λ⟨W7,W8,e⟩=>let g:=aY (hN W7);((z5 Neg.neg (g.symm.map_neg (g (ψ ⟨W7,W8,e⟩)))).trans (neg_neg _)).trans (g.symm_apply_apply _),
    right_inv:=λψ=>z1 λ⟨⟨W7⟩,⟨W8⟩,e⟩=>by
     change -aY (hN W8) (-(aY (hN W8)).symm (ψ ⟨⟨W7⟩,⟨W8⟩,e⟩))=_
     exact nM λx=>by dsimp;rw[map_neg,LinearMap.neg_apply,neg_neg];exact z7 ((aY (hN W8)).apply_symm_apply _) x}
 have hr:∀ φ:iv M N,e1 (fi M N φ)=
    fi (ag N) (ag M) λa=>LinearMap.lcomp K K (φ a.val):=λφ=>
  z1 λ⟨⟨W7⟩,⟨W8⟩,e⟩=>nM λ(β:N.S W8→ₗ[K]K)=>nM λy=>(z5 Neg.neg (β.map_sub _ _)).trans (neg_sub _ _)
 exact Submodule.Quotient.equiv _ _ e1 (Submodule.ext λz=>
  ⟨λ⟨_,⟨φ,rfl⟩,hzx⟩=>hzx▸hr φ▸⟨_,rfl⟩,
   λ⟨φ,hφ⟩=>⟨e1.symm z,⟨λu=>(aY (hN u)).symm (φ ⟨u⟩),e1.injective<|by
     rw[e1.apply_symm_apply,<-hφ,hr];refine z5 _ (z1 λ⟨u⟩=>?_)
     exact(aY (hN u)).apply_symm_apply (φ ⟨u⟩)⟩,e1.apply_symm_apply z⟩⟩)
def c8(M:aa K V):V->ℤ:=λu=>finrank K (M.S u)
lemma eT {M:aa K V} (hM:ab M):c8 M=0↔b4 M:=
 ⟨λh u=>have:=hM u;nG (Int.ofNat.inj (z9 h u)),
  λh=>z1 λu=>by have:=h u;simp[c8,Module.finrank_zero_of_subsingleton]⟩
lemma mh {A B C:aa K V}{f:a6 A B}{g:a6 B C}
  (h:kt f g) (hB:ab B):c8 B=c8 A+c8 C:=
 z1 λu=>by have:=hB u;have:=FiniteDimensional.of_injective (f.p u) (h.inj u);have h1:=LinearMap.finrank_range_add_finrank_ker (g.p u);rw[nB (h.surj u),finrank_top,(h.exact u).linearMap_ker_eq,LinearMap.finrank_range_of_inj (h.inj u)] at h1;simp only[c8,Pi.add_apply];omega
def eg[zB V](v:V):V->ℤ:=λu=>card (zR u v)
def eI[zB V](v:V):V->ℤ:=λu=>card (zR v u)
lemma kW[zB V](v:V):c8 (aB (K:=
  K) v)=eg v:=
 z1 λu=>by change (finrank K (zR u v->K):ℤ)=_;simp[eg]
lemma lH[zB V](v:V):c8 (cx (K:=
  K) v)=eI v:=
 z1 λu=>by change (finrank K (zR v u->K):ℤ)=_;simp[eI]
def av[zI V][zA V](x y:V->ℤ):ℤ:=(∑u:V,x u*y u)-∑u:V,∑w:V,(card (u⟶w):ℤ)*x w*y u
def m4[zI V][zA V](x:V->ℤ):ℤ:=av x x
lemma kq[zI V][zA V](x1 x2 y:V->ℤ):av (x1+x2) y=av x1 y+av x2 y:=by simp only[av,Pi.add_apply,add_mul,mul_add,x7];ring
lemma eS[zI V][zA V](x c Q2:V->ℤ):av x (c+Q2)=av x c+av x Q2:=by simp only[av,Pi.add_apply,mul_add,x7];ring
lemma jW[zI V][zA V](x y:V->ℤ):av x (-y)= -av x y:=by simp only[av,Pi.neg_apply,mul_neg,q6];ring
lemma h9[zI V][zA V]{ι:Type _}(s:Finset ι)(f:ι->V->ℤ)(y:V->ℤ):av (∑i∈s,f i) y=∑i∈s,av (f i) y:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[av]
 | insert _ _ h ih=>rw[p2 h,kq,ih,p2 h]
lemma jV[zI V][zA V]{ι:Type _}(x:V->ℤ)(s:Finset ι)(f:ι->V->ℤ):av x (∑i∈s,f i)=∑i∈s,av x (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp[av]
 | insert _ _ h ih=>rw[p2 h,eS,ih,p2 h]
lemma ga[zI V][zA V](c:ℤ)(x y:V->ℤ):av (c•x) y=c*av x y:=by
 simp only[av,Pi.smul_apply,smul_eq_mul,mul_sub,q8]
 exact z6 (· - ·) (zC λ_ _=>by ring)
  (zC λ_ _=>by
   exact zC λ_ _=>by ring)
lemma fJ[zI V][zA V](c:ℤ)(x y:V->ℤ):av x (c•y)=c*av x y:=by
 simp only[av,Pi.smul_apply,smul_eq_mul,mul_sub,q8]
 exact z6 (· - ·) (zC λ_ _=>by ring)
  (zC λ_ _=>by
   exact zC λ_ _=>by ring)
lemma dY [zI V][zA V]
  {M N:aa K V} (hM:ab M) (e:ab N):
  (finrank K (a6 M N):ℤ)-(finrank K (b9 M N):ℤ)=
   av (c8 M) (c8 N):=by
 have:=λu=>hM u;have:=λu=>e u
 have h0:=LinearMap.finrank_range_add_finrank_ker (fi M N)
 have h1:=Submodule.finrank_quotient_add_finrank (range (fi M N))
 rw[<-(ex M N).finrank_eq] at h0
 simp only[iv,Module.finrank_pi_fintype,de] at h0
 dsimp only[fR] at h1;rw[Module.finrank_pi_fintype] at h1
 simp only[de,Fintype.sum_sigma] at h1
 have h0z:(finrank K (range (fi M N)):ℤ) +
   finrank K (a6 M N)=∑u,c8 M u*c8 N u:=by unfold c8;exact_mod_cast h0
 have h1z:(finrank K (b9 M N):ℤ) +
   finrank K (range (fi M N))=
   ∑u,∑w,(card (u⟶w):ℤ)*(c8 M w*c8 N u):=by
  have c:finrank K (b9 M N)+finrank K (range (fi M N))=
    ∑u,∑w,card (u⟶w)*(finrank K (M.S w) *
     finrank K (N.S u)):=by
   exact h1.trans (zC λu _=>zC λw _=>
    (@Finset.sum_const (u⟶w) ℕ univ _
     (finrank K (M.S w)*finrank K (N.S u))).trans
      (z5 (· * _) od))
  unfold c8;exact_mod_cast c
 simp only[<-mul_assoc] at h1z;unfold av;linarith
open scoped Classical in
lemma l2[zI V][zA V][zB V](u v:V):(card (zR u v):ℤ)=(if _:u=v then 1 else 0) + ∑w:V,(card (u⟶w):ℤ)*card (zR w v):=by
 classical
 have he:zR u v≃PLift (u=v)⊕(Σ w:V,(u⟶w)×zR w v):=
  {toFun:=bf,invFun:=fun |  .inl ⟨h⟩=>h▸.nil | .inr ⟨_,e,q⟩=>e.toPath.comp q,
   left_inv:=λp=>by
    have h:=(dl u).left_inv ⟨v,p⟩;dsimp only[dl] at h
    rcases hs:bf p with ⟨⟨hk⟩⟩ | ⟨w,e,q⟩ <;> rw[hs] at h
    · subst hk;exact(eq_of_heq (Sigma.mk.inj h).2: .nil=p)
    · exact eq_of_heq (Sigma.mk.inj h).2,
   right_inv:=fun
    | .inl ⟨hk⟩=>by cases hk;rfl
    | .inr ⟨w,e,q⟩=>by
     have h:=(dl u).right_inv (.inr ⟨w,e,v,q⟩);dsimp only[dl] at h
     rcases hs:bf (e.toPath.comp q) with ⟨⟨⟩⟩ | ⟨w',e',q'⟩ <;> rw[hs] at h
     · cases h
     · cases h;rfl}
 simp only[Fintype.card_congr he,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,Nat.cast_add,Nat.cast_sum,Nat.cast_mul]
 congr 1;split_ifs with h
 · subst h;simp
 · have:IsEmpty (PLift (u=v)):=⟨λx=>h x.1⟩;simp
open scoped Classical in
lemma eE [zI V][zA V]
  [zB V] (v w:V):
  (card (zR v w):ℤ)=(if _:v=w then 1 else 0) +
   ∑u:V,(card (u⟶w):ℤ)*card (zR v u):=by
 classical
 let S:=Σ u:V,(u⟶w)×zR v u
 have c:(card S:ℤ)=
   ∑u,(card (u⟶w):ℤ)*card (zR v u):=by
  simp only[S,Fintype.card_sigma,Fintype.card_prod,Nat.cast_sum,Nat.cast_mul]
 rw[<-c]
 by_cases hvw:v=w
 ·
  subst hvw;rw[s8 rfl]
  have:=oh
   ({toFun:=fun |  none=> .nil | some ⟨_,e,p⟩=>p.cons e,invFun:=fun |  .nil=>none | .cons p e=>some ⟨_,e,p⟩,left_inv:=fun |  none=>rfl | some _=>rfl,right_inv:=fun |  .nil=>rfl | .cons _ _=>rfl}:Option S≃zR v v)
  rw[Fintype.card_option] at this;omega
 ·
  rw[s9 hvw,t8]
  exact_mod_cast (oh
   ({
     toFun:=λ⟨_,e,p⟩=>p.cons e,
     invFun:=λp=>by cases p with | nil=>exact(hvw rfl).elim | cons q e=>
      exact⟨_,e,q⟩,
     left_inv:=λ⟨_,_,_⟩=>rfl,
     right_inv:=λp=>by cases p with | nil=>exact(hvw rfl).elim | cons _ _=>rfl}:
    S≃zR v w)).symm
lemma iq [zI V][zA V]
  [zB V] (v:V) (y:V->ℤ):av (eg v) y=y v:=by
 classical
 unfold av eg
 have h1:(∑u:V,(card (zR u v):ℤ)*y u)=
   y v+∑u,∑w,(card (u⟶w):ℤ)*card (zR w v)*y u:=by
  classical
  conv_lhs=>arg 2;ext u;rw[l2 u v]
  simp only[add_mul,x7,Finset.sum_mul,dite_mul,one_mul,zero_mul,Finset.sum_dite_eq',mem_univ,if_true]
 linarith
lemma mf [zI V][zA V]
  [zB V] (x:V->ℤ) (v:V):av x (eI v)=x v:=by
 classical
 unfold av eI
 have h1:(∑w:V,x w*(card (zR v w):ℤ))=
   x v+∑w,∑u,(card (u⟶w):ℤ)*x w*card (zR v u):=by
  conv_lhs=>arg 2;ext w;rw[eE v w,mul_add,q8]
  rw[o1]
  refine z6 (· + ·) (by simp) (zC λ_ _=>
   zC λ_ _=>by ring)
 rw[h1,o8];ring
def dH[zI V][zA V][zB V](x:V->ℤ):V->ℤ:=λu=>-av x (eg u)
lemma lI[zI V][zA V][zB V](v:V):dH (eg v)= -eI v:=
 z1 λ_=>by simp only[dH,iq,eg,eI,Pi.neg_apply]
lemma jH [zI V][zA V]
  [zB V] (x:V->ℤ):
  x=∑v:V,(x v-∑w:V,(card (v⟶w):ℤ)*x w)•eg v:=by
 classical
 ext u;simp only[r9,Pi.smul_apply,smul_eq_mul,eg,sub_mul,
  o9,o7]
 have h1:(∑v:V,x v*(card (zR u v):ℤ))=
   x u+∑v,∑w,x v*((card (w⟶v):ℤ)*card (zR u w)):=by
  conv_lhs=>arg 2;ext v;rw[eE u v,mul_add,q8]
  rw[o1];exact z6 (· + ·) (by simp) rfl
 rw[h1,add_sub_assoc]
 suffices (∑v,∑w,x v*((card (w⟶v):ℤ)*card (zR u w)))=
   ∑v,∑w,(card (v⟶w):ℤ)*x w*card (zR u v) by linarith
 rw[o8]
 exact zC λ_ _=>zC λ_ _=>by ring
lemma gb[zI V][zA V][zB V](x y:V->ℤ):av y (dH x)= -av x y:=by
 have hx:=jH x
 have c:dH x=∑v,(x v-∑w,(card (v⟶w):ℤ)*x w)•(-eI v):=by
  conv_lhs=>rw[hx]
  ext u;simp only[dH,h9,ga,iq,r9,
   oI,Pi.neg_apply,pb,eg,eI,<-oa,mul_neg]
 conv_rhs=>rw[hx]
 rw[c,jV,h9,<-oa]
 refine zC λv _=>?_
 rw[fJ,ga,jW,mf,iq,mul_neg]
lemma gc[zI V][zA V][zB V](x y:V->ℤ):av (dH x) (dH y)=av x y:=by rw[gb,gb,neg_neg]
def em (M:aa K V):aa K V where
 S u:=∀W5:V,zR W5 u->M.S W5
 A _:=zJ
 M _:=zJ
 act e:=⟨⟨λf W5 p=>f W5 (p.cons e),λ_ _=>rfl⟩,λ_ _=>rfl⟩
def cH (M:aa K V):aa K V where
 S u:=∀a:oX V,zR a.1 u->M.S a.2.1
 A _:=zJ
 M _:=zJ
 act e:=⟨⟨λf a p=>f a (p.cons e),λ_ _=>rfl⟩,λ_ _=>rfl⟩
def aC [zI V][zA V] (M:aa K V):
  a6 (cH M) (em M) where
 p _:=
  {toFun:=λg W5 p=>
    (∑W7:V,∑e:W7⟶W5,g ⟨W7,W5,e⟩ (e.toPath.comp p)) -
    (∑W8:V,∑e:W5⟶W8,M.act e (g ⟨W5,W8,e⟩ p))
   map_add':=λg1 g2=>z2 λW5 p=>by
    let fn (g:(cH M).S _) (W7:V) (e:W7⟶W5):M.S W5:=
     g ⟨W7,W5,e⟩ (e.toPath.comp p)
    have h1:(∑W7,∑e:W7⟶W5,(fn g1 W7 e+fn g2 W7 e))=
      (∑W7,∑e:W7⟶W5,fn g1 W7 e)+∑W7,∑e:W7⟶W5,fn g2 W7 e:=by
     simp only[x7]
    have h2:(∑W8,∑e:W5⟶W8,M.act e (g1 ⟨W5,W8,e⟩ p+g2 ⟨W5,W8,e⟩ p))=
     (∑W8,∑e:W5⟶W8,M.act e (g1 ⟨W5,W8,e⟩ p)) +
      ∑W8,∑e:W5⟶W8,M.act e (g2 ⟨W5,W8,e⟩ p):=by
     simp only[s5,x7]
    exact(z6 (· - ·) h1 h2).trans (sub_add_sub_comm _ _ _ _).symm
   map_smul':=λc g=>z2 λW5 p=>by
    let fn (W7:V) (e:W7⟶W5):M.S W5:=g ⟨W7,W5,e⟩ (e.toPath.comp p)
    have h1:(∑W7,∑e:W7⟶W5,c•fn W7 e)=c•∑W7,∑e:W7⟶W5,fn W7 e:=by
     simp only[Finset.smul_sum]
    have h2:(∑W8,∑e:W5⟶W8,M.act e (c•g ⟨W5,W8,e⟩ p))=
     c•∑W8,∑e:W5⟶W8,M.act e (g ⟨W5,W8,e⟩ p):=by
     simp only[s7,Finset.smul_sum]
    exact(z6 (· - ·) h1 h2).trans (smul_sub c _ _).symm}
 C _ _:=rfl
abbrev gk[zI V][zA V](M:aa K V):aa K V:=kZ (aC M)
abbrev aW[zI V][zA V](M:aa K V):aa K V:=lU (aC M)
lemma g8[zI V][zA V](M:aa K V)(u:V)(g:(cH M).S u)(W5:V)(p:zR W5 u):(aC M).p u g W5 p=(∑W7,∑e:W7⟶W5,g ⟨W7,W5,e⟩ (e.toPath.comp p)) -∑W8,∑e:W5⟶W8,M.act e (g ⟨W5,W8,e⟩ p):=rfl
lemma ly [Finite V][zD V]
  {M:aa K V} (hM:ab M):ab (em M):=
 λ_=>by have:=λW5=>hM W5;exact Module.Finite.pi
lemma lx [Finite V][∀u v:V,Finite (u⟶v)]
  [zD V]{M:aa K V} (hM:ab M):ab (cH M):=
 λ_=>by have:=p5 V;have:=λa b:V=>p5 (a⟶b);have:Finite (oX V):=zJ;have:=λa:oX V=>hM a.2.1;exact Module.Finite.pi
lemma cI [zI V][zA V]
  [zD V]{M:aa K V} (hM:ab M):ab (gk M):=
 λu=>have:=ly hM u;Module.Finite.quotient K _
lemma aQ[zI V][zA V][zD V]{M:aa K V}(hM:ab M):ab (aW M):=kS _ (lx hM)
lemma kO[zI V][zA V][zD V]{M:aa K V}(_:ab M):ji (gk M):=
 ln (jp (λi:ULift.{1} V=>i.down) λi=>M.S i.down)
  ((jz (aC M)).comp ⟨λ_=>⟨⟨λf W5=>f ⟨W5⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩,
   λ_ _=>rfl⟩) λ_ z=>let⟨f,hf⟩:=oB _ z;
    ⟨λi=>f i.down,hf⟩
lemma bx[zI V][zA V]{M N:aa K V}(f:a6 M N)(u:V)(g:(cH M).S u)(W5:V)(p:zR W5 u):f.p W5 ((aC M).p u g W5 p)=(aC N).p u (λa q=>f.p a.2.1 (g a q)) W5 p:=by rw[g8 (M:=M),r4,s6,s6];simp only[s6,f.C];rfl
lemma ez [zI V][zA V]
  [zB V]{M:aa K V} (hM:ab M):
  c8 (gk M)-c8 (aW M)= -dH (c8 M):=by
 have h1:=mh (ce (aC M)) (lx hM)
 have h2:=mh (kE (aC M)) (ly hM)
 ext u;have:=λv=>hM v
 have e:=z9 h1 u;have c:=z9 h2 u
 simp only[Pi.add_apply] at e c
 have k:c8 (em M) u=∑W5,c8 M W5*card (zR W5 u):=by
  change (finrank K (∀W5,zR W5 u->M.S W5):ℤ)=_;rw[Module.finrank_pi_fintype,Nat.cast_sum];refine zC λW5 _=>?_
  rw[Module.finrank_pi_fintype,Finset.sum_const,od];change ((card (zR W5 u)*finrank K (M.S W5):ℕ):ℤ)=_;rw[Nat.cast_mul,mul_comm];rfl
 have j:c8 (cH M) u=∑W7,∑W8,
   (card (W7⟶W8):ℤ)*c8 M W8*card (zR W7 u):=by
  change (finrank K (∀a:oX V,zR a.1 u->M.S a.2.1):ℤ)=_
  rw[Module.finrank_pi_fintype,p4,Nat.cast_sum]
  refine zC λW7 _=>?_
  rw[p4,Nat.cast_sum];refine zC λW8 _=>?_
  have h0:(∑_:W7⟶W8,finrank K (zR W7 u->M.S W8))=
    card (W7⟶W8)*(card (zR W7 u) *
     finrank K (M.S W8)):=by
   rw[Finset.sum_const,od,smul_eq_mul,Module.finrank_pi_fintype,Finset.sum_const,od,pb]
  rw[h0];push_cast;unfold c8;ring
 rw[j] at e;rw[k] at c
 simp only[Pi.sub_apply,Pi.neg_apply,dH,av,eg,neg_neg];linarith
open scoped Classical in
def dualPiEquiv {ι:Type _}[zI ι]{E:ι->Type 1}
  [∀i,y0 (E i)][∀i,t4 K (E i)]:
  ((∀i,E i)→ₗ[K]K)≃ₗ[K](∀i,E i→ₗ[K]K) where
 toFun α i:=α.comp (LinearMap.single K E i)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
 invFun β:=
  {toFun:=λf=>∑i,β i (f i)
   map_add':=λ_ _=>by simp only[Pi.add_apply,s5,x7]
   map_smul':=λ_ _=>by
    simp only[Pi.smul_apply,s7,RingHom.id_apply,Finset.smul_sum]}
 left_inv α:=nM λf=>by
  classical
  have hf:f=∑i,Pi.single i (f i):=z1 λ_=>by simp
  conv_rhs=>rw[hf]
  rw[s6];rfl
 right_inv β:=z1 λi=>nM λx=>by
  simp only[LinearMap.coe_mk,AddHom.coe_mk,x9,LinearMap.single_apply]
  rw[r8 i (λj _ c=>by rw[r6 c,t5])
   (λh=>absurd (mem_univ _) h),r5]
def iV{ι:Type _}[zI ι]{U:Type 1}[y0 U][t4 K U]:((ι->U)→ₗ[K]K)≃ₗ[K](U→ₗ[K](ι->K)):=
 dualPiEquiv.trans
  {toFun:=λβ=>⟨⟨λx i=>β i x,λx y=>z1 λi=>s5 (β i) x y⟩,
    λc x=>z1 λi=>s7 (β i) c x⟩,
   map_add':=λ_ _=>rfl,map_smul':=λ_ _=>rfl,
   invFun:=λφ i=>(LinearMap.proj i).comp φ,
   left_inv:=λ_=>rfl,right_inv:=λ_=>rfl}
def cW[zI V][zB V](M:aa K V)(v:V):((em M).S v→ₗ[K]K)≃ₗ[K]iv M (aB v):=dualPiEquiv.trans (LinearEquiv.piCongrRight λ_=>iV)
def es[zI V][zA V][zB V](M:aa K V)(v:V):((cH M).S v→ₗ[K]K)≃ₗ[K]fR M (aB v):=
 have:zI (oX V):=Sigma.instFintype
 dualPiEquiv.trans (LinearEquiv.piCongrRight λ_=>iV)
open Classical in
lemma gY [zI V][zA V]
  [zB V] (M:aa K V) (v:V) (α:(em M).S v→ₗ[K]K):
  es M v (α.comp ((aC M).p v))=fi M (aB v) (cW M v α):=
 z1 λ⟨a₁,a₂,ea⟩=>nM λx=>z1 λp=>by
  let s0 (W5) (q:zR W5 v) (y:M.S W5):(em M).S v:=
   Pi.single W5 (Pi.single q y)
  let s1:(cH M).S v:=Pi.single ⟨a₁,a₂,ea⟩ (Pi.single p x)
  have hsg0 {ι:Type}[d1:zE ι]{d2:zE ι}{E:ι->Type 1}
    [∀i,y0 (E i)][∀i,t4 K (E i)] (i:ι) (y:E i):
    @LinearMap.single K ι _ E _ _ d2 i y=@Pi.single ι E _ d1 i y:=by
   cases Subsingleton.elim d1 d2;rfl
  have hsg1 {ι:Type 1}[d1:zE ι]{d2:zE ι}{E:ι->Type 1}
    [∀i,y0 (E i)][∀i,t4 K (E i)] (i:ι) (y:E i):
    @LinearMap.single K ι _ E _ _ d2 i y=@Pi.single ι E _ d1 i y:=by
   cases Subsingleton.elim d1 d2;rfl
  have j:es M v (α.comp ((aC M).p v)) ⟨a₁,a₂,ea⟩ x p=
    α ((aC M).p v s1):=
   z5 (λz=>α ((aC M).p v z)) ((hsg1 (⟨a₁,a₂,ea⟩:oX V) _).trans (z5 (Pi.single (⟨a₁,a₂,ea⟩:oX V)) (hsg1 (E:=λ_=>M.S a₂) p x)))
  have c (W5) (q:zR W5 v) (y:M.S W5):
    cW M v α W5 y q=α (s0 W5 q y):=
   z5 α ((hsg0 (E:=λw=>zR w v->M.S w) W5 _).trans (z5 (Pi.single W5) (hsg1 (E:=λ_=>M.S W5) q y)))
  have hS:(∑q:zR a₂ v,if ea.toPath.comp q=p then
    cW M v α a₂ x q else 0)=
    α (∑q:zR a₂ v,if ea.toPath.comp q=p then s0 a₂ q x else 0):=
   (zC λq _=>by
    split_ifs <;> [exact c a₂ q x;exact α.map_zero.symm]).trans (s6 α _ _).symm
  rw[j];change _=(∑q:zR a₂ v,if ea.toPath.comp q=p then
    cW M v α a₂ x q else 0)-cW M v α a₁ (M.act ea x) p
  rw[hS,c,<-r4]
  refine z5 α<|z2 λW5 q=>?_
  have sn:∀{b:oX V},b≠⟨a₁,a₂,ea⟩->s1 b=0:=λ{b} k=>@single_eq_of_ne (oX V) (λa=>zR a.1 v->M.S a.2.1) _ _ ⟨a₁,a₂,ea⟩ b k (Pi.single p x)
  rw[g8];refine z6 (HSub.hSub (α:=M.S W5)) ?_ ?_
  ·
   by_cases h:W5=a₂
   ·
    subst h
    refine((aE (M:=M.S W5) a₁ (λW7=>∑e:W7⟶W5,s1 ⟨W7,W5,e⟩ (e.toPath.comp q)) λW7 k=>z8 λe _=>z9 (sn (b:=⟨W7,W5,e⟩) λg=>k (z5 Sigma.fst g)) _).trans
      (aE (M:=M.S W5) ea (λe:a₁⟶W5=>s1 ⟨a₁,W5,e⟩ (e.toPath.comp q)) λe k=>z9 (sn (b:=⟨a₁,W5,e⟩) λg=>k (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj g).2)).2)) _)).trans ?_
    have hs:(∑q':zR W5 v,
      if ea.toPath.comp q'=p then s0 W5 q' x else 0) W5 q=
      if ea.toPath.comp q=p then x else 0:=by
     exact(z9 (r9 W5 univ λq'=>if ea.toPath.comp q'=p then s0 W5 q' x else 0) q).trans ((r9 q univ _).trans ((aE q _ λq' k=>if c:ea.toPath.comp q'=p then (z5 (λf:(em M).S v=>f W5 q) (t7 c)).trans ((z9 (@single_eq_same V (λw=>zR w v->M.S w) _ _ W5 _) q).trans (@single_eq_of_ne (zR W5 v) (λ_=>M.S W5) _ _ q' q k.symm x)) else z5 (λf:(em M).S v=>f W5 q) (t6 c)).trans (if c:ea.toPath.comp q=p then ((z5 (λf:(em M).S v=>f W5 q) (t7 c)).trans ((z9 (@single_eq_same V (λw=>zR w v->M.S w) _ _ W5 _) q).trans (@single_eq_same (zR W5 v) (λ_=>M.S W5) _ _ q x))).trans (t7 c).symm else (z5 (λf:(em M).S v=>f W5 q) (t6 c)).trans (t6 c).symm)))
    rw[hs];exact(z9 (@single_eq_same (oX V) (λa=>zR a.1 v->M.S a.2.1) _ _ ⟨a₁,W5,ea⟩ _) _).trans (Pi.single_apply p x _)
   ·
    refine(z8 λW7 _=>z8 λ(e:W7⟶W5) _=>z9 (sn (b:=⟨W7,W5,e⟩) λg=>h (z5 (λt:oX V=>t.2.1) g)) (e.toPath.comp q)).trans ?_
    exact((z9 (r9 W5 univ λq'=>if ea.toPath.comp q'=p then s0 a₂ q' x else 0) q).trans ((r9 q univ _).trans (z8 λq' _=>if c:ea.toPath.comp q'=p then (z5 (λf:(em M).S v=>f W5 q) (t7 c)).trans (z9 (@single_eq_of_ne V (λw=>zR w v->M.S w) _ _ a₂ W5 h _) q) else z5 (λf:(em M).S v=>f W5 q) (t6 c)))).symm
  ·
   by_cases h:W5=a₁
   ·
    subst h
    refine((aE a₂ (λW8=>∑e:W5⟶W8,M.act e (s1 ⟨W5,W8,e⟩ q)) λW8 k=>z8 λe _=>((z5 (λt:zR W5 v->M.S W8=>M.act e (t q)) (sn (b:=⟨W5,W8,e⟩) λg=>k (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj g).2)).1)).trans (M.act e).map_zero)).trans
      (aE ea (λe:W5⟶a₂=>M.act e (s1 ⟨W5,a₂,e⟩ q)) λe k=>((z5 (λt:zR W5 v->M.S a₂=>M.act e (t q)) (sn (b:=⟨W5,a₂,e⟩) λg=>k (eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj g).2)).2))).trans (M.act e).map_zero))).trans ?_
    simp only[s1,s0,r5,Pi.single_apply,apply_ite (M.act ea),t5]
   · simp only[s0,r6 h,Pi.zero_apply];exact z8 λW8 _=>z8 λe _=>by rw[sn λg=>h (z5 Sigma.fst g),oJ,t5]
def bn [zI V][zA V]
   [zB V] (M:aa K V) (v:V):
   ((gk M).S v→ₗ[K]K)≃ₗ[K]a6 M (aB v):=
 let e0:=cW M v;let eK:=ex M (aB v)
 ⟨⟨⟨λβ=>eK.symm ⟨e0 (β.comp (zK _)),by
     rw[LinearMap.mem_ker,<-gY,LinearEquiv.map_eq_zero_iff]
     exact nM λg=>(z5 β ((nW _).mpr ⟨g,rfl⟩)).trans β.map_zero⟩,
   λa b=>eK.injective<|oq<|(z5 Subtype.val (eK.apply_symm_apply _)).trans<|by
     rw[s5,Submodule.coe_add,eK.apply_symm_apply,eK.apply_symm_apply,<-s5];rfl⟩,
   λc a=>eK.injective<|oq<|(z5 Subtype.val (eK.apply_symm_apply _)).trans<|by
     rw[s7,SetLike.val_smul,eK.apply_symm_apply,<-s7];rfl⟩,
  λf=>liftQ _ (e0.symm (eK f).1) λ_ ⟨g,hg⟩=>hg▸by
    have h1:(es M v) ((e0.symm (eK f).1).comp ((aC M).p v))=0:=by rw[gY,e0.apply_symm_apply];exact(eK f).2
    exact z7 ((es M v).map_eq_zero_iff.mp h1) g,
  λ_=>nM λx=>Quotient.inductionOn' x λy=>by change (e0.symm (eK (eK.symm _)).1) y=_;rw[eK.apply_symm_apply,e0.symm_apply_apply];rfl,
  λ_=>eK.injective<|oq (by
    rw[eK.apply_symm_apply];exact e0.apply_symm_apply _)⟩
lemma mg{U:Type 1}[y0 U][t4 K U]{S:Submodule K U}(β:S→ₗ[K]K):∃ γ:U→ₗ[K]K,γ.comp S.subtype=β:=by obtain⟨r,hr⟩:=S.subtype.exists_leftInverse_of_injective S.ker_subtype;exact⟨β.comp r,by rw[LinearMap.comp_assoc,hr,LinearMap.comp_id]⟩
def homTracePair {U W:Type 1}[y0 U][t4 K U]
  [zF K U][y0 W][t4 K W][zF K W]:
  (W→ₗ[K]U)≃ₗ[K]((U→ₗ[K]W)→ₗ[K]K):=by
 let c:(W→ₗ[K]U)→ₗ[K]((U→ₗ[K]W)→ₗ[K]K):=
  (LinearMap.llcomp K U W U).compr₂ (LinearMap.trace K U)
 have hi:oM c:=λg1 g2 h=>nJ<|by
  classical
  let bU:=Module.Basis.ofVectorSpace K U;let bW:=Module.Basis.ofVectorSpace K W
  have:=p5 (Module.Basis.ofVectorSpaceIndex K U);refine bW.ext λj=>bU.repr.injective<|Finsupp.ext λi=>?_
  have h0:=z7 (nK h:c g1-c g2=0)
   (bU.constr K λk=>if k=i then bW j else 0)
  have ht:LinearMap.trace K U ((g1-g2).comp
    (bU.constr K λk=>if k=i then bW j else 0))=0:=by
   rw[<-r4] at h0;exact h0
  rw[LinearMap.trace_eq_matrix_trace K bU,Matrix.trace] at ht
  simp only[Matrix.diag_apply,LinearMap.toMatrix_apply,x9,Module.Basis.constr_basis] at ht
  rw[aE i _ λk hk=>by
   rw[t6 hk,t5,t5,Finsupp.zero_apply],
   t7 rfl] at ht
  simpa only[r4,Finsupp.sub_apply,LinearMap.zero_apply,t5,Finsupp.zero_apply] using ht
 exact nU c ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
  (by rw[Subspace.dual_finrank_eq,de,de,mul_comm])).mp hi⟩
def jD [zI V][zA V]
  {M N:aa K V} (hM:ab M) (c:ab N):
  (∀a:oX V,N.S a.1→ₗ[K]M.S a.2.1)≃ₗ[K](fR M N→ₗ[K]K):=
 have:=λu=>hM u;have:=λu=>c u
 have:zI (oX V):=Sigma.instFintype
 (LinearEquiv.piCongrRight λ_=>homTracePair).trans dualPiEquiv.symm
lemma l5 [zI V][zA V]
  {M N:aa K V} (hM:ab M) (c:ab N)
  (γ:∀a:oX V,N.S a.1→ₗ[K]M.S a.2.1) (ψ:fR M N):
  jD hM c γ ψ=∑W7,∑W8,∑e:W7⟶W8,
   (have:=hM W8;have:=c W7;homTracePair (γ ⟨W7,W8,e⟩) (ψ ⟨W7,W8,e⟩)):=by
 have:=λu=>hM u;have:=λu=>c u
 have:zI (oX V):=Sigma.instFintype
 exact(p4 (f:=λa:oX V=>homTracePair (γ a) (ψ a))).trans (zC λW7 _=>p4 (f:=λb: Σ W8,W7⟶W8=>homTracePair (γ ⟨W7,b.1,b.2⟩) (ψ ⟨W7,b.1,b.2⟩)))
lemma iW [zI V][zA V]
  {M N:aa K V} (hM:ab M) (c:ab N)
  (γ:∀a:oX V,N.S a.1→ₗ[K]M.S a.2.1) (φ:iv M N):
  jD hM c γ (fi M N φ)=∑W5,
   (have:=hM W5;have:=c W5;homTracePair
    ((∑W7,∑e:W7⟶W5,γ ⟨W7,W5,e⟩ ∘ₗ N.act e) -
     ∑W8,∑e:W5⟶W8,M.act e ∘ₗ γ ⟨W5,W8,e⟩) (φ W5)):=by
 have:=λu=>hM u;have:=λu=>c u
 have sT2 {u:V}{E:V->Type 1}[∀w,zI (E w)]
   (F:∀w,E w->N.S u→ₗ[K]M.S u):
   homTracePair (∑w,∑e,F w e) (φ u)=∑w,∑e,homTracePair (F w e) (φ u):=by
  let ev:(N.S u→ₗ[K]M.S u) →+ K:=
   mk' (λf=>homTracePair f (φ u)) λa b=>z7 (homTracePair.map_add a b) (φ u)
  exact(s6 ev (λw=>∑e,F w e) univ).trans (zC λw _=>s6 ev (F w) univ)
 have hL:=(l5 hM c γ (fi M N φ)).trans<|
  (zC λW7 _=>(zC λW8 _=>
   (zC λe _=>r4 (homTracePair (γ ⟨W7,W8,e⟩)) ((N.act e).comp (φ W8)) ((φ W7).comp (M.act e))).trans (o9 _ _)).trans
    (o9 _ _)).trans (o9 _ _)
 have hR:(∑W5,homTracePair ((∑W7,∑e:W7⟶W5,γ ⟨W7,W5,e⟩ ∘ₗ N.act e) -
   ∑W8,∑e:W5⟶W8,M.act e ∘ₗ γ ⟨W5,W8,e⟩) (φ W5))=
   (∑W5,∑W7,∑e:W7⟶W5,homTracePair (γ ⟨W7,W5,e⟩ ∘ₗ N.act e) (φ W5)) - ∑W5,∑W8,∑e:W5⟶W8,homTracePair (M.act e ∘ₗ γ ⟨W5,W8,e⟩) (φ W5):=
  (zC λW5 _=>(z7 (r4 (homTracePair (K:=K)) _ _)
   (φ W5)).trans<|z6 (· - ·)
   (sT2 λW7 (e:W7⟶W5)=>γ ⟨W7,W5,e⟩ ∘ₗ N.act e)
   (sT2 λW8 (e:W5⟶W8)=>M.act e ∘ₗ γ ⟨W5,W8,e⟩)).trans (o9 _ _)
 have k {W7 W8:V} (e:W7⟶W8):
   homTracePair (γ ⟨W7,W8,e⟩) ((N.act e).comp (φ W8))=homTracePair ((γ ⟨W7,W8,e⟩).comp (N.act e)) (φ W8):=
  z5 (LinearMap.trace K _) (LinearMap.comp_assoc (φ W8) (N.act e) (γ ⟨W7,W8,e⟩)).symm
 have j {W7 W8:V} (e:W7⟶W8):
   homTracePair (γ ⟨W7,W8,e⟩) ((φ W7).comp (M.act e))=homTracePair ((M.act e).comp (γ ⟨W7,W8,e⟩)) (φ W7):=
  (z5 (LinearMap.trace K _) (LinearMap.comp_assoc (M.act e) (φ W7) (γ ⟨W7,W8,e⟩)).symm).trans ((LinearMap.trace_comp_comm' ((γ ⟨W7,W8,e⟩).comp (φ W7)) (M.act e)).symm.trans (z5 (LinearMap.trace K _) (LinearMap.comp_assoc (φ W7) (γ ⟨W7,W8,e⟩) (M.act e)).symm))
 exact hL.trans<|(z6 (· - ·)
  (Finset.sum_comm.trans<|zC λ_ _=>zC λ_ _=>zC λe _=>k e)
  (zC λ_ _=>zC λ_ _=>zC λe _=>j e)).trans hR.symm
lemma jC [zI V][zA V]
  {M N:aa K V} (hM:ab M) (c:ab N)
  (γ:∀a:oX V,N.S a.1→ₗ[K]M.S a.2.1):
  (∀ φ,jD hM c γ (fi M N φ)=0)↔
   ∀W5,(∑W7,∑e:W7⟶W5,γ ⟨W7,W5,e⟩ ∘ₗ N.act e)=
    ∑W8,∑e:W5⟶W8,M.act e ∘ₗ γ ⟨W5,W8,e⟩:=by
 classical have:=λu=>hM u;have:=λu=>c u
 let δu (u:V):=(∑W7,∑e:W7⟶u,γ ⟨W7,u,e⟩ ∘ₗ N.act e) -
  ∑W8,∑e:u⟶W8,M.act e ∘ₗ γ ⟨u,W8,e⟩
 exact⟨λh W5=>nJ<|homTracePair.injective<|nM λf=>by
   let dc:=Classical.decEq V
   let φ:iv M N:=λu=>@dite _ (W5=u) (dc W5 u) (λhk=>hk▸f) λ_=>0
   have h1:=aE W5 (λu=>homTracePair (δu u) (φ u)) λu g=>
    (z5 (homTracePair (δu u)) (@dif_neg _ (dc W5 u) g.symm _ _ _)).trans (t5 _)
   have h2:φ W5=f:=@dif_pos _ (dc W5 W5) rfl _ _ _
   exact(z5 (homTracePair (δu W5)) h2.symm).trans
    (h1.symm.trans ((iW hM c γ φ).symm.trans ((h φ).trans (by rw[t5];rfl)))),
  λh φ=>(iW hM c γ φ).trans<|z8 λW5 _=>by
   change homTracePair (δu W5) (φ W5)=0
   rw[show δu W5=0 from nK (h W5),t5];rfl⟩
def jE [zI V][zA V]
  {M N:aa K V} (hM:ab M) (j:ab N):
  (b9 M N→ₗ[K]K)≃ₗ[K]a6 N (aW M):=by
 have:=λu=>hM u;have:=λu=>j u;let pr:=jD hM j
 let ev (θ:a6 N (aW M)) (a:oX V):N.S a.1→ₗ[K]M.S a.2.1:=
  ⟨⟨λy=>(θ.p a.1 y).1 a .nil,λx y=>by simp only[s5];rfl⟩,
   λc x=>by simp only[s7];rfl⟩
 have ap1:∀{W7 W8:V}(e:W7⟶W8) (z:N.S W8),N.aP e.toPath z=N.act e z:=
  λe z=>(N.actPath_cons .nil e z).trans (N.actPath_nil _)
 have tap:∀{u w:V}(p:zR u w) (z:(aW M).S w) (a:oX V)
    (p':zR a.1 u),((aW M).aP p z).1 a p'=z.1 a (p'.comp p):=λp=>by
  induction p with
  | nil=>exact λz a p'=>by rw[aa.actPath_nil];rfl
  | cons _ e ih=>exact λz a p'=>by rw[aa.actPath_cons];exact ih ((aW M).act e z) a p'
 have evS2 {u:V} (z:N.S u) {E:V->Type 1}[∀w,zI (E w)]
    (F:∀w,E w->N.S u→ₗ[K]M.S u):
    (∑w,∑e,F w e) z=∑w,∑e,F w e z:=
  let ev:=mk' (λg:N.S u→ₗ[K]M.S u=>g z) λ_ _=>rfl
  (s6 ev (λw=>∑e,F w e) univ).trans (zC λw _=>s6 ev (F w) univ)
 let a0 (α:b9 M N→ₗ[K]K):a6 N (aW M):=
  ⟨λ_=>⟨⟨λy=>⟨λa p=>pr.symm (α.comp (zK _)) a (N.aP p y),
      z2 λW5 p=>nK<|by
       let γ:=pr.symm (α.comp (zK _))
       have hγ:=z7 ((jC hM j γ).mp (λφ=>by
        rw[pr.apply_symm_apply]
        exact(z5 α ((nW _).mpr ⟨φ,rfl⟩)).trans α.map_zero)
        W5) (N.aP p y)
       let z:N.S W5:=N.aP p y
       let g1 (W7:V) (e:W7⟶W5):N.S W5→ₗ[K]M.S W5:=
        (γ ⟨W7,W5,e⟩:N.S W7→ₗ[K]M.S W5) ∘ₗ N.act e
       let g2 (W8:V) (e:W5⟶W8):N.S W5→ₗ[K]M.S W5:=
        M.act e ∘ₗ (γ ⟨W5,W8,e⟩:N.S W5→ₗ[K]M.S W8)
       change (∑W7:V,∑e:W7⟶W5,
          (γ ⟨W7,W5,e⟩:N.S W7→ₗ[K]M.S W5) (N.aP (e.toPath.comp p) y))=
        ∑W8:V,∑e:W5⟶W8,g2 W8 e z
       have h1:(∑W7:V,∑e:W7⟶W5,
          (γ ⟨W7,W5,e⟩:N.S W7→ₗ[K]M.S W5) (N.aP (e.toPath.comp p) y))=
          ∑W7:V,∑e:W7⟶W5,g1 W7 e z:=
        zC λW7 _=>zC λe _=>z5 (γ ⟨W7,W5,e⟩:N.S W7→ₗ[K]M.S W5) ((N.actPath_comp e.toPath p y).trans (ap1 e z))
       exact h1.trans<|(evS2 z g1).symm.trans<|hγ.trans (evS2 z g2)⟩,
    λ_ _=>oq<|z2 λ_ _=>by simp only[s5];rfl⟩,
    λ_ _=>oq<|z2 λ_ _=>by simp only[s7];rfl⟩,
   λe y=>oq<|z2 λa p=>z5 (pr.symm (α.comp (zK _)) a) (N.actPath_cons p e y).symm⟩
 refine nU ⟨⟨a0,
  λα β=>a6.ext<|z1 λ_=>nM λy=>oq<|z2 λa p=>z5 (λk=>k a (N.aP p y)) (pr.symm.map_add (α.comp (zK _)) (β.comp (zK _)))⟩,
  λc α=>a6.ext<|z1 λ_=>nM λy=>oq<|z2 λa p=>z5 (λk=>k a (N.aP p y)) (pr.symm.map_smul c (α.comp (zK _)))⟩
  ⟨λQ6 Q7 h=>nM<|nZ λx=>
    z7 (pr.symm.injective (a₁:=Q6.comp (zK _))
      (a₂:=Q7.comp (zK _))<|z1 λa=>nM λy=>
       by
         have hk:pr.symm (Q6.comp (zK _)) a (N.aP .nil y)=
             pr.symm (Q7.comp (zK _)) a (N.aP .nil y):=
            z9 (z9 (z5 Subtype.val (z5 (λk:a6 _ _=>k.p a.1 y) h)) a) .nil
         simpa only[aa.actPath_nil] using hk) x,
   λθ=>⟨liftQ _ (pr (ev θ)) λ_ h=>
      let⟨φ,e⟩:=nv h;e▸(jC hM j _).mpr
      (λW5=>nM λy=>
       (evS2 y λW7 (e:W7⟶W5)=>ev θ ⟨W7,W5,e⟩ ∘ₗ N.act e).trans<|
       ((zC λW7 _=>zC λe _=>
        (z9 (z9 (z5 Subtype.val (θ.C e y)) ⟨W7,W5,e⟩) .nil).trans (z5 ((θ.p W5 y).1 ⟨W7,W5,e⟩) e.toPath.nil_comp.symm)).trans
         (nJ (z9 (z9 (θ.p W5 y).2 W5) .nil))).trans
       (evS2 y λW8 (e:W5⟶W8)=>M.act e ∘ₗ ev θ ⟨W5,W8,e⟩).symm) φ,
    a6.ext<|z1 λ_=>nM λy=>oq<|
      z2 λa p=>by
       change pr.symm (pr (ev θ)) a (N.aP p y)=(θ.p _ y).1 a p;rw[pr.symm_apply_apply]
       exact(z9 (z9 (z5 Subtype.val (θ.comm_path p y)) a) .nil).trans ((tap p (θ.p _ y) a .nil).trans (z5 ((θ.p _ y).1 a) p.nil_comp))⟩⟩
lemma fI [zI V][zA V]
  {M N:aa K V} (hM:ab M) (c:ab N):
  finrank K (b9 M N)=finrank K (a6 N (aW M)):=by
 have:=fp hM c
 rw[<-Subspace.dual_finrank_eq (K:=K) (V:=b9 M N),(jE hM c).finrank_eq]
lemma ite_dec.{u}{α:Type u}{P:Prop}{c d2:Decidable P}(a b:α):@ite α P c a b=@ite α P d2 a b:=
 by cases Subsingleton.elim c d2;rfl
lemma lR [zI V][zA V]
  [zB V] (v u:V)
  (g:(cH (aB (K:=K) v)).S u) (p:zR v u):
  (∑W5:V,∑q:zR W5 v,
   (aC (aB (K:=K) v)).p u g W5 (q.comp p) q)=0:=by
 classical
 have ev (W5:V) (q:zR W5 v):
   (aC (aB (K:=K) v)).p u g W5 (q.comp p) q=
   (∑W7:V,∑e:W7⟶W5,g ⟨W7,W5,e⟩ (e.toPath.comp (q.comp p)) q) -
    ∑W8:V,∑e:W5⟶W8,∑r2:zR W8 v,
     if e.toPath.comp r2=q then g ⟨W5,W8,e⟩ (q.comp p) r2 else 0:=by
  rw[g8]
  refine(bR (ι:=V)
   (mk' (λk:zR W5 v->K=>k q) λ_ _=>rfl)
   (λW7 (e:W7⟶W5)=>g ⟨W7,W5,e⟩ (e.toPath.comp (q.comp p)))
   (λW8 (e:W5⟶W8)=>(aB (K:=K) v).act e (g ⟨W5,W8,e⟩ (q.comp p)))).trans
    (z5 (_ - ·)<|zC λW8 _=>zC λe _=>zC λr2 _=>ite_dec _ _)
 let A (W5:V) (q:zR W5 v):K:=
  ∑W7:V,∑e:W7⟶W5,g ⟨W7,W5,e⟩ (e.toPath.comp (q.comp p)) q
 let B (W5:V) (q:zR W5 v):K:=
  ∑W8:V,∑e:W5⟶W8,∑r2:zR W8 v,
   if e.toPath.comp r2=q then g ⟨W5,W8,e⟩ (q.comp p) r2 else 0
 have h0:(∑W5:V,∑q:zR W5 v,
   (aC (aB (K:=K) v)).p u g W5 (q.comp p) q)=
   (∑W5,∑q,A W5 q)-∑W5,∑q,B W5 q:=
  (zC λW5 _=>(zC λq _=>ev W5 q).trans
   (o9 (A W5) (B W5))).trans
    (o9 (λW5=>∑q,A W5 q) (λW5=>∑q,B W5 q))
 rw[h0,sub_eq_zero]
 have hL:(∑W5,∑q,A W5 q)=∑W5:V,∑W7:V,∑e:W7⟶W5,∑q:zR W5 v,
   g ⟨W7,W5,e⟩ ((e.toPath.comp q).comp p) q:=by
  refine zC λW5 _=>Finset.sum_comm.trans<|zC λW7 _=>Finset.sum_comm.trans<|zC λe _=>zC λq _=>?_
  exact z5 (g ⟨W7,W5,e⟩ · q) (e.toPath.comp_assoc q p).symm
 have hR:(∑W7,∑q,B W7 q)=∑W7:V,∑W5:V,∑e:W7⟶W5,∑r2:zR W5 v,
   g ⟨W7,W5,e⟩ ((e.toPath.comp r2).comp p) r2:=by
  refine zC λW7 _=>Finset.sum_comm.trans<|zC λW5 _=>Finset.sum_comm.trans<|zC λe _=>Finset.sum_comm.trans<|zC λr2 _=>?_
  exact(aE (e.toPath.comp r2)
   (λq=>if e.toPath.comp r2=q then g ⟨W7,W5,e⟩ (q.comp p) r2 else 0)
   λ_ k=>t6 k.symm).trans (t7 rfl)
 exact hL.trans (hR.trans o8).symm
def mb [zI V][zA V]
  [zB V] (v:V):aX (gk (aB (K:=K) v)) (cx v):=by
 classical
 let l (u):(gk (aB (K:=K) v)).S u→ₗ[K](cx v).S u:=liftQ _
  ⟨⟨λf p=>∑W5,∑q,f W5 (q.comp p) q,
    λ_ _=>z1 λ_=>(zC λ_ _=>o1).trans o1⟩,
   λ_ _=>z1 λ_=>(zC λ_ _=>(o6 ..).symm).trans (o6 ..).symm⟩
  λ_ h=>let⟨g,e⟩:=nv h;e▸funext (lR v u g)
 refine az ⟨l,λa=>nZ λf=>z1 λp=>zC λ_ _=>zC λq _=>z5 (f _ · q) (q.comp_cons p a).symm⟩ λu=>?_
 have hs:oL (l u):=λα=>
  let fα:(em (aB (K:=K) v)).S u:=λW5 q r=>
    if h:v=W5 then if r=h▸(.nil:zR v v) then α (h▸q) else 0 else 0
  ⟨Submodule.Quotient.mk fα,z1 λp=>
    (aE v (λW5=>∑q:zR W5 v,fα W5 (q.comp p) q) λ_ h=>z8 λ_ _=>s9 h.symm).trans<|
    (aE (.nil:zR v v) (λq=>fα v (q.comp p) q) λ_ h=>(s8 rfl).trans (t6 h)).trans<|
    (s8 rfl).trans<|(t7 (rfl:(.nil:zR v v)= .nil)).trans (z5 α p.nil_comp)⟩
 have:zF K ((gk (aB (K:=K) v)).S u):=
  cI (iH (K:=K) v) u
 have:zF K ((cx (K:=K) v).S u):=jt (K:=K) v u
 have:zF K ((aB (K:=K) u).S v):=iH (K:=K) u v
 exact⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank<|
  (Subspace.dual_finrank_eq (K:=K) (V:=(gk (aB (K:=K) v)).S u)).symm.trans<|
  (bn (aB (K:=K) v) u).finrank_eq.trans (bu v (aB (K:=K) u)).finrank_eq).mpr hs,hs⟩
lemma gw[zI V][zA V][zB V]{P:aa K V}(hf:ab P)(h:Subsingleton (b9 P (aW P))):b4 (aW P):=
 λu=>⟨λx y=>by
  have h0:a6.id (aW P)=0:=(jE hf (aQ hf)).symm.toEquiv.subsingleton.elim _ _
  exact(z5 (λk:a6 _ _=>k.p u x) h0).trans (z5 (λk:a6 _ _=>k.p u y) h0).symm⟩
lemma d5 [zI V][zA V]
  [zB V]
  {P:aa K V} (hf:ab P) (hP:eX P):b4 (aW P):=
 have:=bA hP (aW _);gw hf this
def am[zB V](M:aa K V):Prop:=∀v:V,Subsingleton (a6 M (aB v))
def gS(M:aa K V):Prop:=∀v:V,Subsingleton (a6 (cx v) M)
lemma cE [zI V][zA V]
   [zB V]{M:aa K V} (hM:ab M):
   b4 (gk M)↔am M:=
 ⟨λh v=>have:=h v;(bn M v).symm.toEquiv.subsingleton,
  λh v=>by
    have:=cI hM v;have:=h v
    exact kk (bn M v).toEquiv.subsingleton⟩
lemma fs[zI V][zA V][zB V]{M:aa K V}(hM:ab M)(c:am M):c8 (aW M)=dH (c8 M):=by have h:=ez hM;rw[(eT (cI hM)).mpr ((cE hM).mpr c),zero_sub] at h;exact neg_inj.mp h
lemma ie [zB V]
  {M N:aa K V} (e:aX M N) (h:am M):am N:=
 λv=>have:=h v;(aT e (.refl _)).symm.toEquiv.subsingleton
lemma iM {M N:aa K V} (e:aX M N) (h:gS M):
  gS N:=
 λv=>have:=h v;(aT (.refl _) e).symm.toEquiv.subsingleton
lemma g6 [zI V][zA V]
  [zD V]{M:aa K V} (hM:ab M):
  gS (aW M):=λv=>by
 have:=c5 (mc v) M
 exact(jE hM (jt _)).symm.toEquiv.subsingleton
lemma m8 [zI V][zA V]
  [zB V]{M:aa K V} (hM:ab M):
  ∃P U:aa K V,ab P/\eX P/\(∀Z,am Z->Subsingleton (a6 Z P))/\
   ab U/\am U/\zN (aX M (bo P U)):=by
 classical
 have go (n):∀{M:aa K V},ab M->(∑u,finrank K (M.S u))=n->
   ∃P U,ab P/\eX P/\(∀Z,am Z->Subsingleton (a6 Z P))/\
    ab U/\am U/\zN (aX M (bo P U)):=by
  induction n using v5 with
  | h n ih=>
   intro M hM hn;by_cases e:am M
   ·
    exact⟨mD,M,λ_=>show zF K PUnit from zJ,λ_ _ φ=>
      ⟨0,a6.ext<|z1 λu=>nM λx:PUnit=>(t5 _).trans (t5 (φ.p u)).symm⟩,
     λ_ _=>⟨λ_ _=>a6.ext<|z1 λ_=>nM λ_=>rfl⟩,hM,e,
     ⟨az (er ..) λ_=>⟨λ_ _=>z5 Prod.snd,λp=>⟨p.2,zP rfl rfl⟩⟩⟩⟩
   ·
    obtain⟨w,φ,hφ⟩:∃w,∃ φ:a6 M (aB w),φ≠0:=by by_contra h;exact e λw=>⟨λa b=>nJ (not_not.mp λg=>h ⟨w,_,g⟩)⟩
    have j:eX (md φ):=ko (gq w) (fE φ) λ_=>Subtype.val_injective;obtain⟨sc,hsc⟩:=j (jT φ) (ce φ).surj (.id _)
    let eM:=(fX (ce φ) sc hsc).symm
    have hpos:0<∑u,finrank K ((md φ).S u):=Nat.pos_of_ne_zero λh0=>
     hφ<|a6.ext<|z1 λu=>nM λx=>z5 Subtype.val<|(have:=kT φ hM u
      nG (Finset.sum_eq_zero_iff.mp h0 u (mem_univ u))).elim ⟨_,x,rfl⟩ 0
    have heq (u):finrank K (M.S u)=finrank K ((lU φ).S u) +
      finrank K ((md φ).S u):=
     have:=kS φ hM u;have:=kT φ hM u;(eM.equiv u).finrank_eq.trans Module.finrank_prod
    obtain⟨P',U,hP',pP',sP',hU,npU,⟨eK⟩⟩:=
     ih _ (by simp_rw [<-hn,heq,Finset.sum_add_distrib];omega) (kS φ hM) rfl
    exact⟨bo (md φ) P',U,λu=>
      have:=kT φ hM u;have:=hP' u
      show zF K ((md φ).S u×P'.S u) from zJ,
     λg hg ψ=>let⟨s1,h1⟩:=j g hg (ψ.comp (dO ..))
      let⟨s2,h2⟩:=pP' g hg (ψ.comp (er ..))
      ⟨s1.comp (cR ..)+s2.comp (cw ..),
       a6.ext<|z1 λu=>nM λ⟨a,b⟩=>by
         have e1:g.p u (s1.p u a)=ψ.p u (a,0):=
           z5 (λk:a6 _ _=>k.p u a) h1
         have e2:g.p u (s2.p u b)=ψ.p u (0,b):=
           z5 (λk:a6 _ _=>k.p u b) h2
         exact((g.p u).map_add _ _).trans<|(z6 (· + ·) e1 e2).trans<|((ψ.p u).map_add (a,0) (0,b)).symm.trans (z5 (ψ.p u) (zP (t9 a) (t8 b)))⟩,
     λZ hZ=>⟨λa b=>a6.ext<|z1 λu=>nM λz=>zP
      (oq<|z5 (λk:a6 _ _=>k.p u z) ((hZ w).elim ((fE φ).comp ((cR ..).comp a)) ((fE φ).comp ((cR ..).comp b))))
      (z5 (λk:a6 _ _=>k.p u z) ((sP' Z hZ).elim ((cw ..).comp a) ((cw ..).comp b)))⟩,
     hU,npU,⟨eM.trans<|az ⟨λu=>⟨⟨λq=>
       ((q.2,(eK.hom.p u q.1).1),(eK.hom.p u q.1).2),
      λx y=>by
       change ((x.2+y.2,(eK.hom.p u (x.1+y.1)).1),(eK.hom.p u (x.1+y.1)).2)=_
       rw[s5];rfl⟩,
      λc x=>by
       change ((c•x.2,(eK.hom.p u (c•x.1)).1),(eK.hom.p u (c•x.1)).2)=_
       rw[s7];rfl⟩,
      λc q=>by
       change ((_,(eK.hom.p _ ((lU φ).act c q.1)).1),(eK.hom.p _ ((lU φ).act c q.1)).2)=_
       rw[eK.hom.C c q.1];rfl⟩
      λu=>nC
       ⟨λt=>(eK.inv.p u (t.1.2,t.2),t.1.1),
        λq=>zP (eK.left_inv u q.1) rfl,
        λ⟨⟨_,t2⟩,t3⟩=>by
          have ht:=Prod.mk.inj (eK.right_inv u (t2,t3))
          exact zP (zP rfl ht.1) ht.2⟩⟩⟩
 exact go _ hM rfl
def f7 [zI V][zA V]{M N:aa K V}
  (f:a6 M N):a6 (gk M) (gk N) where
 p _:=mapQ _ _
  ⟨⟨λg W5 p=>f.p W5 (g W5 p),λ_ _=>z2 λ_ _=>s5 _ _ _⟩,
   λ_ _=>z2 λ_ _=>s7 _ _ _⟩
  λ_ ⟨h,hh⟩=>⟨λa p=>f.p a.2.1 (h a p),by
   rw[<-hh];refine z2 λW5 p=>?_
   exact(bx f _ h W5 p).symm⟩
 C _ z:=by obtain⟨_,rfl⟩:=oB _ z;rfl
def ix [zI V][zA V]{M N:aa K V}
  (f:a6 M N):a6 (aW M) (aW N) where
 p _:=
  {toFun:=λg=>⟨λa p=>f.p a.2.1 (g.1 a p),z2 λW5 p=>by
    refine(bx f _ g.1 W5 p).symm.trans ?_
    have h0:(aC M).p _ g.1 W5 p=0:=z9 (z9 g.2 W5) p
    rw[h0];exact t5 _⟩
   map_add':=λ_ _=>oq<|z2 λ_ _=>s5 _ _ _
   map_smul':=λ_ _=>oq<|z2 λ_ _=>s7 _ _ _}
 C _ _:=rfl
def mv[zI V][zA V]{M N:aa K V}(e:aX M N):aX (gk M) (gk N):=
 ⟨f7 e.hom,f7 e.inv,
  λ_ z=>by
   obtain⟨_,rfl⟩:=oB _ z
   exact z5 (zK _) (z2 λ_ _=>e.left_inv _ _),
  λ_ z=>by
   obtain⟨_,rfl⟩:=oB _ z
   exact z5 (zK _) (z2 λ_ _=>e.right_inv _ _)⟩
def iy[zI V][zA V]{M N:aa K V}(e:aX M N):aX (aW M) (aW N):=
 ⟨ix e.hom,ix e.inv,
  λ_ _=>oq<|z2 λ_ _=>e.left_inv _ _,
  λ_ _=>oq<|z2 λ_ _=>e.right_inv _ _⟩
def nd[zI V][zA V](M N:aa K V):aX (gk (bo M N)) (bo (gk M) (gk N)):=
 az ⟨λu=>((f7 (cR M N)).p u).prod ((f7 (cw M N)).p u),
   λe x=>zP ((f7 _).C e x) ((f7 _).C e x)⟩
  λ_=>⟨λz1 c h=>by
    obtain⟨f1,rfl⟩:=oB _ z1
    obtain⟨w,rfl⟩:=oB _ c
    obtain⟨g1,k⟩:=(nX _).mp (z5 Prod.fst h)
    obtain⟨g2,j⟩:=(nX _).mp (z5 Prod.snd h)
    exact(nX _).mpr ⟨λa p=>(g1 a p,g2 a p),
     z2 λW5 p=>zP
      ((bx (cR M N) _ (λa q=>(g1 a q,g2 a q)) W5 p).trans (z9 (z9 k W5) p))
      ((bx (cw M N) _ (λa q=>(g1 a q,g2 a q)) W5 p).trans (z9 (z9 j W5) p))⟩,
   λ⟨z1,c⟩=>by
    obtain⟨f1,rfl⟩:=oB _ z1;obtain⟨w,rfl⟩:=oB _ c
    exact⟨zK _ λW5 p=>(f1 W5 p,w W5 p),rfl⟩⟩
def m5[zI V][zA V](M N:aa K V):aX (aW (bo M N)) (bo (aW M) (aW N)):=
 az ⟨λu=>((ix (cR M N)).p u).prod ((ix (cw M N)).p u),
   λe x=>zP ((ix _).C e x) ((ix _).C e x)⟩
  λ_=>⟨λ_ _ h=>oq<|z2 λa p=>zP
    (z9 (z9 (z5 Subtype.val (z5 Prod.fst h)) a) p)
    (z9 (z9 (z5 Subtype.val (z5 Prod.snd h)) a) p),
   λ⟨g1,g2⟩=>⟨⟨λa p=>(g1.1 a p,g2.1 a p),
    z2 λW5 p=>zP
     ((bx (cR M N) _ (λa q=>(g1.1 a q,g2.1 a q)) W5 p).trans (z9 (z9 g1.2 W5) p))
     ((bx (cw M N) _ (λa q=>(g1.1 a q,g2.1 a q)) W5 p).trans (z9 (z9 g2.2 W5) p))⟩,rfl⟩⟩
def jK[zI V][zA V](N:aa K V):aa K V:=cL (ag (aW (ag N)))
def iw{A B:aa K (OppV (OppV V))}(f:a6 A B):a6 (cL A) (cL B):=⟨λu=>f.p ⟨⟨u⟩⟩,λ{W7 W8} e x=>f.C (W7:=⟨⟨W7⟩⟩) (W8:=⟨⟨W8⟩⟩) e x⟩
def lu{A B:aa K (OppV (OppV V))}(e:aX A B):aX (cL A) (cL B):=⟨iw e.hom,iw e.inv,λu=>e.left_inv ⟨⟨u⟩⟩,λu=>e.right_inv ⟨⟨u⟩⟩⟩
def kV{M N:aa K V}(e:aX M N):aX (ag N) (ag M):=
 ⟨dU e.hom,dU e.inv,
  λa (α:_→ₗ[K]K)=>nM λx=>z5 α (e.right_inv a.val x),
  λa (α:_→ₗ[K]K)=>nM λx=>z5 α (e.left_inv a.val x)⟩
def n9[zI V][zA V]{M N:aa K V}(e:aX M N):aX (jK M) (jK N):=lu (kV (iy (kV e)))
def n8 [zI V][zA V]
  [zD V]{M N:aa K V} (hM:ab M) (j:ab N):
  (b9 M N→ₗ[K]K)≃ₗ[K]a6 (jK N) M:=by
 have:∀a b:OppV V,Finite (zR a b):=λa b=>
  Finite.of_equiv _ (aI a b)
 have k:ab (ag M):=fq hM
 have c:ab (ag N):=fq j
 let e1:(b9 M N→ₗ[K]K)≃ₗ[K](b9 (ag N) (ag M)→ₗ[K]K):=
  ⟨⟨⟨λα=>α.comp (ds j).symm.toLinearMap,λ_ _=>rfl⟩,λ_ _=>rfl⟩,
   λβ=>β.comp (ds j).toLinearMap,
   λα=>nM λz=>z5 α ((ds j).symm_apply_apply z),
   λβ=>nM λz=>z5 β ((ds j).apply_symm_apply z)⟩
 let e2:(b9 (ag N) (ag M)→ₗ[K]K)≃ₗ[K]a6 (ag M) (aW (ag N)):=
  jE c k
 let e3:a6 (ag M) (aW (ag N))≃ₗ[K]
    a6 (ag (aW (ag N))) (ag (ag M)):=gs (aQ c)
 let e4:a6 (ag (aW (ag N))) (ag (ag M))≃ₗ[K]
    a6 (jK N) (cL (ag (ag M))):=
  ⟨⟨⟨iw,λ_ _=>rfl⟩,λ_ _=>rfl⟩,
   λf=>⟨λa=>f.p a.val.val,λe x=>f.C e x⟩,
   λ_=>a6.ext<|z1 λ⟨⟨_⟩⟩=>rfl,λ_=>rfl⟩
 let w:a6 (jK N) (cL (ag (ag M)))≃ₗ[K]a6 (jK N) M:=
  aT (aX.refl (jK N)) (fN M hM).symm
 exact e1.trans (e2.trans (e3.trans (e4.trans w)))
lemma dual_factor_of_ker {U W:Type 1}[y0 U][t4 K U]
  [y0 W][t4 K W] (f:U→ₗ[K]W) (β:U→ₗ[K]K)
  (h:∀x,f x=0->β x=0):∃ γ:W→ₗ[K]K,γ.comp f=β:=by
 let q:range f→ₗ[K]K:=
  (liftQ f.ker β h).comp f.quotKerEquivRange.symm.toLinearMap
 obtain⟨γ,hγ⟩:=mg q
 exact⟨γ,nM λx=>(z7 hγ ⟨f x,⟨x,rfl⟩⟩).trans<|
  by
   have hk:f.quotKerEquivRange (Submodule.Quotient.mk x)=⟨f x,⟨x,rfl⟩⟩:=rfl;change liftQ f.ker β h (f.quotKerEquivRange.symm ⟨f x,⟨x,rfl⟩⟩)=β x
   rw[<-hk,LinearEquiv.symm_apply_apply];rfl⟩
open Classical in
lemma iI [zI V][zA V]
  [zB V]{M:aa K V}
  (c:ab (cH M)):
  have:∀a b:OppV V,zI (zR a b):=λa b=> .ofEquiv _ (aI a b)
  Subsingleton (b9 (ag (cH M)) (aW (ag (cH M)))):=by
 intro _
 let I1:=cH M
 have:Subsingleton (b9 (cL (ag (aW (ag I1)))) I1):=
  c5 (jp (λa:oX V=>a.1) λa=>M.S a.2.1) (cL (ag (aW (ag I1))))
 let mp:fR (cL (ag (aW (ag I1)))) (cL (ag (ag I1)))→ₗ[K]
   fR (ag (aW (ag I1))) (ag (ag I1)):=
  {toFun:=λψ a=>ψ ⟨a.1.1.1,a.2.1.1.1,a.2.2⟩,map_add':=λ_ _=>rfl,map_smul':=λ_ _=>rfl}
 have hs:oL ((mapQ
    (range (fi (cL (ag (aW (ag I1)))) (cL (ag (ag I1)))))
    (range (fi (ag (aW (ag I1))) (ag (ag I1)))) mp
   λ_ h=>let⟨φ,hφ⟩:=nv h
    ⟨λa=>φ a.1.1,by rw[<-hφ];rfl⟩).comp
   (c7 (.id _) (fN I1 c).hom)):=
  λz=>Quotient.inductionOn' z λψ=>⟨c7 (.id _) (fN I1 c).inv
   (Submodule.Quotient.mk λa=>ψ ⟨⟨⟨a.1⟩⟩,⟨⟨a.2.1⟩⟩,a.2.2⟩),
   z5 (zK _)<|z1 λa=>nM λx=>(fN I1 c).right_inv _ (ψ a x)⟩
 have:=hs.subsingleton
 exact(ds (M:=ag I1) (aQ (fq c))).toEquiv.subsingleton
open Classical in
def gr[zI V][zB V]{ι:Type 1}[zI ι](sr:ι->V)(W:ι->Type 1)[∀k,y0 (W k)][∀k,t4 K (W k)](v:V):a6 (cx (K:=
   K) v) ⟨λw=>∀k,zR (sr k) w->W k,λ_=>zJ,λ_=>zJ,λe=>⟨⟨λf k q=>f k (q.cons e),λ_ _=>rfl⟩,λ_ _=>rfl⟩⟩≃ₗ[K](∀k,zR v (sr k)->W k):=
 ⟨⟨⟨λf k p=>f.p (sr k) (Pi.single p 1) k .nil,λ_ _=>rfl⟩,λ_ _=>rfl⟩,
  λc=>⟨λ_=>⟨⟨λφ k q=>∑p,φ (p.comp q)•c k p,
      λφ₁ φ₂=>z2 λk q=>(zC λp _=>add_smul (φ₁ _) (φ₂ _) (c k p)).trans o1⟩,
      λr φ=>z2 λk q=>(zC λp _=>mul_smul r (φ _) (c k p)).trans (oc (r:=r)).symm⟩,
    λ_ _=>z2 λ_ _=>zC λ_ _=>by
      rw[Path.comp_cons];rfl⟩,
  λf=>a6.ext<|z1 λw=>nM λφ=>z2 λk q=>by
    have h0:∀{b}(r:zR (sr k) b) (ψ:(cx (K:=K) v).S b),
        f.p b ψ k r=f.p (sr k) (λp=>ψ (p.comp r)) k .nil:=by
      intro b r;induction r with
      | nil=>intro ψ;exact z5 (λg=>f.p (sr k) g k .nil) (z1 λp=>z5 ψ p.comp_nil.symm)
      | cons r0 e ih=>
        intro ψ
        have h1:f.p _ ψ k (r0.cons e)=f.p _ ((cx v).act e ψ) k r0:=
         (z9 (z9 (f.C e ψ) k) r0).symm
        exact(h1.trans (ih ((cx v).act e ψ))).trans (z5 (λg=>f.p (sr k) g k .nil) (z1 λp=>z5 ψ (p.comp_cons r0 e).symm))
    have h1:((λp:zR v (sr k)=>φ (p.comp q)):(cx (K:=K) v).S (sr k))=
        ∑p:zR v (sr k),φ (p.comp q)•(Pi.single p (1:K):
         (cx (K:=K) v).S (sr k)):=z1 λp=>by
      simp only[r9,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
      exact((aE p (λr=>if p=r then φ (r.comp q) else 0) λ_ h=>t6 h.symm).trans (t7 rfl)).symm
    refine((h0 q φ).trans ?_).symm;rw[h1];refine(z9 (z9 (s6 (f.p (sr k)) _ univ) k) .nil).trans ?_
    simp only[r9];exact zC λc _=>z9 (z9 ((f.p (sr k)).map_smul _ _) k) .nil,
  λc=>z2 λk p=>
    (aE p _ λ_ h=>by
      rw[Path.comp_nil,r6 h,zero_smul]).trans
       (by rw[Path.comp_nil,r5,one_smul])⟩
lemma x5 [zI V][zA V][zB V]{M:aa K V}(hM:ab M)(aM:am M):∃dD:a6 (cL (ag (gk (ag (em M))))) (jK (aW M)),(∀v,oL (dD.p v))∧∀v β,dD.p v β=0↔∃γ:(gk (ag (cH M))).S ⟨v⟩→ₗ[K]K,γ.comp ((f7 (dU (aC M))).p ⟨v⟩)=β:=by
 classical
 have:∀a b:OppV V,zI (zR a b):=λa b=> .ofEquiv _ (aI a b)
 let I0:=em M;let I1:=cH M;let T:=aW M;have:=λu=>hM u;have a3:ab I1:=λ_=>Module.Finite.pi
 let i:a6 (ag I0) (ag I1):=dU (aC M);let p:a6 (ag I1) (ag T):=dU (mw (aC M))
 have hi(a):oM (i.p a):=λ_ _ h=>nM λy=>let⟨x,hx⟩:=nv ((nW _).mp (((cE hM).mpr aM a.val).elim (Submodule.Quotient.mk y) 0));hx▸z7 h x
 have hxp(a):oK (i.p a) (p.p a):=λβ=>⟨λh=>dual_factor_of_ker ((aC M).p a.val) β λx hx=>z7 h ⟨x,hx⟩,by rintro⟨(γ:_→ₗ[K]K),rfl⟩;exact nM λx=>(z5 γ x.2).trans γ.map_zero⟩
 have hzt1:b4 (aW (ag I1)):=gw (fq a3)<|iI a3
 let n1{A B:aa K (OppV V)}(f:a6 A B):a6 (cH A) (cH B):=⟨λ_=>⟨⟨λg k q=>f.p k.2.1 (g k q),λ_ _=>z2 λ_ _=>s5 ..⟩,λ_ _=>z2 λ_ _=>s7 ..⟩,λ_ _=>rfl⟩
 let n0{A B:aa K (OppV V)}(f:a6 A B):a6 (em A) (em B):=⟨λ_=>⟨⟨λg k q=>f.p k (g k q),λ_ _=>z2 λ_ _=>s5 ..⟩,λ_ _=>z2 λ_ _=>s7 ..⟩,λ_ _=>rfl⟩
 have p1(a:OppV V):oL ((n1 p).p a)∧oK ((n1 i).p a) ((n1 p).p a):=⟨λg=>⟨λk q=>(mg (g k q)).choose,z2 λk q=>(mg (g k q)).choose_spec⟩,λg=>⟨λh=>⟨λk q=>((hxp _ _).mp (z9 (z9 h k) q)).choose,z2 λk q=>((hxp _ _).mp (z9 (z9 h k) q)).choose_spec⟩,by rintro⟨_,rfl⟩;exact z2 λ_ _=>(hxp _).apply_apply_eq_zero _⟩⟩
 have p0(a:OppV V):oL ((n0 p).p a)∧oK ((n0 i).p a) ((n0 p).p a):=⟨λg=>⟨λk q=>(mg (g k q)).choose,z2 λk q=>(mg (g k q)).choose_spec⟩,λg=>⟨λh=>⟨λk q=>((hxp _ _).mp (z9 (z9 h k) q)).choose,z2 λk q=>((hxp _ _).mp (z9 (z9 h k) q)).choose_spec⟩,by rintro⟨_,rfl⟩;exact z2 λ_ _=>(hxp _).apply_apply_eq_zero _⟩⟩
 have hsn(a:OppV V):=dZ ((aC (ag I0)).p a) ((aC (ag I1)).p a) ((aC (ag T)).p a) ((n1 i).p a) ((n1 p).p a) ((n0 i).p a) ((n0 p).p a) (λ_ _ h=>z2 λW5 q=>hi W5 (z9 (z9 h W5) q)) (p1 a).1 (p0 a).1 (p1 a).2 (p0 a).2 (λg=>z2 λW5 q=>(bx i a g W5 q).symm) (λg=>z2 λW5 q=>(bx p a g W5 q).symm)
 let δ:a6 (aW (ag T)) (gk (ag I0)):=⟨λa=>(hsn a).choose,λ{a₁ a₂} e c=>by
  obtain⟨b,hb⟩:=(p1 a₂).1 c.1;have b0:(aC (ag T)).p a₂ ((n1 p).p a₂ b)=0:=hb.symm▸c.2;obtain⟨a0,ad⟩:=((p0 a₂).2 ((aC (ag I1)).p a₂ b)).mp ((z2 λW5 q=>bx p a₂ b W5 q).trans b0)
  exact((hsn a₁).choose_spec.1 ((aW (ag T)).act e c) ((cH (ag I1)).act e b) ((em (ag I0)).act e a0) ((n1 p).C e b▸z5 ((cH (ag T)).act e) hb) ((n0 i).C e a0▸((z5 ((em (ag I1)).act e) ad).trans ((aC (ag I1)).C e b).symm))).trans (z5 ((gk (ag I0)).act e) ((hsn a₂).choose_spec.1 c b a0 hb ad)).symm⟩
 exact⟨iw (dU δ),λv β=>dual_factor_of_ker (δ.p ⟨v⟩) β λx h=>by obtain⟨w,hw⟩:=((hsn ⟨v⟩).choose_spec.2.2.1 x).mp h;rw[<-hw,(hzt1 ⟨v⟩).elim w 0];exact β.map_zero,λv β=>have hx:=(hsn ⟨v⟩).choose_spec.2.2.2.1;⟨λh=>dual_factor_of_ker ((f7 i).p ⟨v⟩) β λ_ hz=>let⟨c,hc⟩:=(hx _).mp hz;hc▸z7 h c,by rintro⟨(γ:_→ₗ[K]K),rfl⟩;exact nM λc=>(z5 γ (hx.apply_apply_eq_zero c)).trans γ.map_zero⟩⟩
open scoped Classical in lemma x8 [zI V][zA V][zB V]{M:aa K V}(hM:ab M):∃(e0:∀v,((gk (ag (em M))).S ⟨v⟩→ₗ[K]K)≃ₗ[K]∀W5,zR v W5->M.S W5)(e1:∀v,((gk (ag (cH M))).S ⟨v⟩→ₗ[K]K)≃ₗ[K]∀a:oX V,zR v a.1->M.S a.2.1),(∀v (γ:(gk (ag (cH M))).S ⟨v⟩→ₗ[K]K) W5 p,e0 v (γ.comp ((f7 (dU (aC M))).p ⟨v⟩)) W5 p=(∑W7,∑e:W7⟶W5,∑p1,if p1.cons e=p then e1 v γ ⟨W7,W5,e⟩ p1 else 0)-∑W8,∑e:W5⟶W8,M.act e (e1 v γ ⟨W5,W8,e⟩ p))∧∃ev:a6 (cL (ag (gk (ag (em M))))) M,∀v β,ev.p v β=∑W5,∑p,M.aP p (e0 v β W5 p):=by
 have:∀a b:OppV V,zI (zR a b):=λa b=> .ofEquiv _ (aI a b)
 let I0:=em M;let I1:=cH M;let i:a6 (ag I0) (ag I1):=dU (aC M);have:=λu=>hM u;have j:ab I0:=λ_=>Module.Finite.pi;have a3:ab I1:=λ_=>Module.Finite.pi
 let jEq {I:aa K V} (hI:ab I) v:a6 (ag I) (aB (K:=K) ⟨v⟩)≃ₗ[K]a6 (cx v) I:=
  (aT (.refl _) (hG v).symm).trans (gs hI).symm
 let cEq1 (v:V):=gr (K:=K) (λa:oX V=>a.1) (λa=>M.S a.2.1) v
 let I0':aa K V:=⟨λw=>∀k:ULift.{1} V,zR k.1 w->M.S k.1,
  λ_=>zJ,λ_=>zJ,
  λe=>⟨⟨λf k q=>f k (q.cons e),λ_ _=>rfl⟩,λ_ _=>rfl⟩⟩
 let cEq0 (v:V):a6 (cx (K:=K) v) I0≃ₗ[K](∀W5,zR v W5->M.S W5):=
  ((aT (.refl _)
    (⟨⟨λ_=>⟨⟨λf k=>f k.1,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩,
      ⟨λ_=>⟨⟨λf W5=>f ⟨W5⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩,
      λ_ _=>rfl,λ_ _=>rfl⟩:aX I0 I0')).trans
    (gr (K:=K) (λk:ULift.{1} V=>k.1) (λk=>M.S k.1) v)).trans
    ⟨⟨⟨λf W5=>f ⟨W5⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λf k=>f k.1,λ_=>rfl,λ_=>rfl⟩
 let E0 v:=((bn (ag I0) ⟨v⟩).trans (jEq j v)).trans (cEq0 v)
 let E1 v:=((bn (ag I1) ⟨v⟩).trans (jEq a3 v)).trans (cEq1 v)
 refine⟨E0,E1,λv γ W5 p=>?_,?_⟩
 ·
  let f1:=jEq a3 v (bn (ag I1) ⟨v⟩ γ)
  have hnu:bn (ag I0) ⟨v⟩ (γ.comp ((f7 i).p ⟨v⟩))=(bn (ag I1) ⟨v⟩ γ).comp i:=a6.ext<|z1 λa=>nM λα=>z1 λrp=>z5 γ (z5 (zK _) (z2 λu q=>by simp only[LinearMap.coe_single];show i.p u _=_;exact if h1:u=a then by subst h1;simp only[r5];exact if h2:q=rp then by subst h2;simp only[r5] else by simp only[Pi.single_apply,t6 h2,t5] else ((z5 (i.p u) (z9 (s9 h1) q)).trans (i.p u).map_zero).trans (by symm;exact z9 (s9 h1) q)))
  have hj:jEq j v (bn (ag I0) ⟨v⟩ (γ.comp ((f7 i).p ⟨v⟩)))=(aC M).comp f1:=by rw[hnu];exact(jEq j v).symm.injective ((LinearEquiv.symm_apply_apply ..).trans (a6.ext<|z1 λ⟨w⟩=>nM λα=>z1 λrp=>(z5 (λk:a6 (ag I1) (aB ⟨v⟩)=>k.p ⟨w⟩ (i.p ⟨w⟩ α) rp) ((jEq a3 v).symm_apply_apply (bn (ag I1) ⟨v⟩ γ))).symm))
  change cEq0 v (jEq j v (bn (ag I0) ⟨v⟩ (γ.comp ((f7 i).p ⟨v⟩)))) W5 p=_
  rw[hj]
  change (aC M).p W5 (f1.p W5 (Pi.single p 1)) W5 .nil=_
  rw[<-(cEq1 v).symm_apply_apply f1]
  let sp:zR v W5->K:=Pi.single p 1
  rw[g8];exact z6 (· - ·) (zC λW7 _=>zC λe _=>zC λp1 _=>((z5 (λt=>sp t•E1 v γ ⟨W7,W5,e⟩ p1) ((z5 (p1.comp ·) e.toPath.comp_nil).trans (Path.comp_toPath_eq_cons p1 e))).trans (by dsimp only[sp];rw[Pi.single_apply];split_ifs <;> [exact one_smul K _;exact zero_smul K _]))) (zC λW8 _=>zC λe _=>z5 (M.act e) ((aE p (λr:zR v W5=>sp (r.comp .nil)•E1 v γ ⟨W5,W8,e⟩ r) λr h=>(z5 (λt=>sp t•E1 v γ ⟨W5,W8,e⟩ r) r.comp_nil).trans ((z5 (·•E1 v γ ⟨W5,W8,e⟩ r) (@single_eq_of_ne (zR v W5) (λ_=>K) _ _ p r h 1)).trans (zero_smul K _))).trans ((z5 (λt=>sp t•E1 v γ ⟨W5,W8,e⟩ p) p.comp_nil).trans ((z5 (·•E1 v γ ⟨W5,W8,e⟩ p) (@single_eq_same (zR v W5) (λ_=>K) _ _ p 1)).trans (one_smul K _)))))
 refine⟨⟨λv=>⟨⟨λβ=>∑W5,∑p,M.aP p (E0 v β W5 p),
    λa b=>(zC λW5 _=>(zC λp _=>(z5 (M.aP p) (z9 (z9 ((E0 v).map_add a b) W5) p)).trans ((M.aP p).map_add _ _)).trans o1).trans o1⟩,
    λc a=>(zC λW5 _=>(zC λp _=>
      (z5 (M.aP p) (z9 (z9 ((E0 v).map_smul c a) W5) p)).trans ((M.aP p).map_smul c _)).trans (oc (r:=c)).symm).trans
       (oc (r:=c)).symm⟩,
   λ{v1 v2} e β=>by
     have hE:∀W5 p1,E0 v1 (β.comp ((gk (ag I0)).act e)) W5 p1=
         ∑W9,if e.toPath.comp W9=p1 then E0 v2 β W5 W9 else 0:=λW5 p1=>by
       let je:a6 (cx (K:=K) v1) (cx v2):=
         ⟨λ_=>⟨⟨λφ W9=>φ (e.toPath.comp W9),λ_ _=>rfl⟩,λ_ _=>rfl⟩,λe' φ=>z1 λW9=>z5 φ (e.toPath.comp_cons W9 e').symm⟩
       let f0:=jEq j v2 (bn (ag I0) ⟨v2⟩ β)
       have h1:jEq j v1 (bn (ag I0) ⟨v1⟩ (β.comp ((gk (ag I0)).act e)))=
           f0.comp je:=(jEq j v1).symm.injective<|(LinearEquiv.symm_apply_apply ..).trans<|
         a6.ext<|z1 λ⟨w⟩=>nM λα=>z1 λrp=>by
           have:=j w;symm;refine(z7 ((evalEquiv K _).apply_symm_apply _) α).trans ?_
           let ki:(zR v2 w->K)→ₗ[K]K:=(hG (K:=K) v2).inv.p ⟨w⟩ ((bn (ag I0) ⟨v2⟩ β).p ⟨w⟩ α);let f0':zR v2 w->K:=je.p w (dm (a7 rp));refine(((z5 ki (k5 (K:=K) f0')).trans (s6 ki _ _)).trans (zC λq _=>(ki.map_smul (f0' q) _).trans (z5 (f0' q * ·) ((z5 ki (z5 dm (ae q).symm)).trans (z9 ((hG v2).right_inv ⟨w⟩ _) (al q)))))).trans ?_
           let L:=β.comp (zK (range ((aC (ag I0)).p ⟨v2⟩)));let ce {u}(r:zR u ⟨v2⟩):=@Path.cons (OppV V) _ u ⟨v2⟩ ⟨v1⟩ r e
           let S{x}(r:zR (⟨w⟩:OppV V) ⟨x⟩):∀u:OppV V,zR u ⟨x⟩->(ag I0).S u:=Pi.single ⟨w⟩ (Pi.single r α)
           have sg{x}(r:zR (⟨w⟩:OppV V) ⟨x⟩){d e'}:@LinearMap.single K _ _ (λu=>zR u ⟨x⟩->(ag I0).S u) _ _ d ⟨w⟩ (@LinearMap.single K _ _ (λ_=>(ag I0).S ⟨w⟩) _ _ e' r α)=S r:=z2 λu q=>by simp only[LinearMap.coe_single,S];exact if h:u=⟨w⟩ then by subst h;exact(z9 (s8 rfl) q).trans (by rw[r5];exact if k:q=r then (s8 k).trans (by symm;exact s8 k) else (s9 k).trans (by symm;exact s9 k)) else (z9 (s9 h) q).trans (by symm;exact z9 (s9 h) q)
           have k1(q:zR v2 w):e.toPath.comp q=a7 rp↔ce (al q)=rp:=⟨λk=>by have:=z5 al k;rwa[ff,aA,show al e.toPath=Quiver.Hom.toPath (V:=OppV V) e from by simp[al,Quiver.Hom.toPath],q5] at this,λk=>by rw[<-k,a7];exact z5 (e.toPath.comp ·) (ae q).symm⟩
           let F(r:zR (⟨w⟩:OppV V) ⟨v2⟩):=if ce r=rp then S r else 0
           refine((zC λq _=>by dsimp only[f0',je,dm];exact if h:e.toPath.comp q=a7 rp then (z5 (·*_) (if_pos h)).trans ((one_mul _).trans ((z5 L (sg _)).trans (z5 L (if_pos ((k1 q).mp h)).symm))) else (z5 (·*_) (if_neg h)).trans ((zero_mul _).trans (L.map_zero.symm.trans (z5 L (if_neg (mt (k1 q).mpr h)).symm)))).trans (Fintype.sum_equiv ⟨al,a7,ae,aA⟩ _ (λr=>L (F r)) λ_=>rfl)).trans (((map_sum L _ _).symm.trans (z5 L (z2 λu r=>?_))).trans (z5 (λg=>L ((em (ag I0)).act (W7:=⟨v2⟩) (W8:=⟨v1⟩) e g)) (sg rp)).symm)
           have ap(r'):F r' u r=if ce r'=rp then S r' u r else 0:=by dsimp only[F];split_ifs <;> rfl
           refine(z9 (r9 u univ F) r).trans ((r9 r univ _).trans ((zC λr' _=>ap r').trans ?_));exact if hu:u=⟨w⟩ then by subst hu;exact(aE r _ λr' hr=>by split_ifs <;> [exact(z9 (s8 rfl) r).trans (s9 hr.symm);rfl]).trans (by split_ifs with hc <;> [exact(z9 (s8 rfl) r).trans ((s8 rfl).trans (by subst hc;symm;exact(z9 (s8 rfl) _).trans (s8 rfl)));exact by symm;exact(z9 (s8 rfl) _).trans (s9 hc)]) else (z8 λ_ _=>by split_ifs <;> [exact z9 (s9 hu) r;rfl]).trans (by symm;exact z9 (s9 hu) _)
       change cEq0 v1 (jEq j v1 (bn (ag I0) ⟨v1⟩ (β.comp ((gk (ag I0)).act e)))) W5 p1=_;rw[h1,<-(cEq0 v2).symm_apply_apply f0]
       change (∑W9:zR v2 W5,(Pi.single p1 (1:K):zR v1 W5->K) (e.toPath.comp W9)•(E0 v2 β W5 W9))=_
       exact zC λW9 _=>by
         rw[Pi.single_apply];split_ifs <;> [exact one_smul K _;exact zero_smul K _]
     exact(zC λW5 _=>(((zC λp1 _=>(z5 (M.aP p1) (hE W5 p1)).trans ((s6 (M.aP p1) _ _).trans (zC λW9 _=>(apply_ite (M.aP p1) (e.toPath.comp W9=p1) (E0 v2 β W5 W9) 0).trans (if_congr Iff.rfl rfl (M.aP p1).map_zero)))).trans o8).trans (zC λW9 _=>(aE (e.toPath.comp W9) (λp1=>if e.toPath.comp W9=p1 then M.aP p1 (E0 v2 β W5 W9) else 0) λ_ h=>t6 h.symm).trans ((t7 rfl).trans ((M.actPath_comp e.toPath W9 _).trans (by simp only[Quiver.Hom.toPath,aa.aP,nN,nQ]))))).trans (s6 (M.act e) _ _).symm).trans (s6 (M.act e) _ _).symm⟩,λ_ _=>rfl⟩
lemma gi [zI V][zA V][zB V]{M:aa K V}(hM:ab M)(aM:am M):zN (aX (jK (aW M)) M):=by
 classical
 obtain⟨dD,hdDs,hdDk⟩:=x5 hM aM;obtain⟨e0,e1,hEd,ev',hv⟩:=x8 hM
 let ac{u v}(e:u⟶v):=(M.act e).toAddMonoidHom
 let pr{a b}(q:zR a b):=@Path.rec V _ a (λ{b} _=>M.S b→+M.S a) (.id _) (λ_ e ih=>ih.comp (ac e)) b q
 have hP{a b}(q:zR a b):∀m,pr q m=M.aP q m:=by induction q with
  | nil=>intro _;simp only[pr,aa.aP,LinearMap.id_apply];rfl
  | cons _ e ih=>intro m;exact(ih (M.act e m)).trans (by simp only[aa.aP,x9])
 have hkeq(v)(β):dD.p v β=0↔ev'.p v β=0:=by
  obtain⟨s1,s2,_⟩:=eh M.S ac v
  have hE'(γ)(u)(p):e0 v (γ.comp ((f7 (dU (aC M))).p ⟨v⟩)) u p=(∑W7,∑e:W7⟶u,∑p1:zR v W7,if p1.cons e=p then e1 v γ ⟨W7,u,e⟩ p1 else 0)-∑W8,∑e:u⟶W8,ac e (e1 v γ ⟨u,W8,e⟩ p):=hEd v γ u p
  refine(hdDk v β).trans ⟨λ⟨γ,hγ⟩=>?_,λh=>?_⟩
  · subst hγ;let β:=γ.comp ((f7 (dU (aC M))).p ⟨v⟩)
    have t0:=z9 (z9 (s2 (e0 v β)) v) .nil;dsimp only[Pi.add_apply] at t0;rw[dif_pos rfl,if_pos rfl] at t0
    have hs1:(λ(a:oX V)(p1:zR v a.1)=>∑w,∑q:zR a.2.1 w,pr q (e0 v β w ((p1.cons a.2.2).comp q)))=e1 v γ:=by refine Eq.trans ?_ (s1 (e1 v γ));exact z2 λa p1=>zC λw _=>zC λq _=>z5 (pr q) (hE' γ w _)
    have t1:=z5 (λg:∀a:oX V,zR v a.1->M.S a.2.1=>(∑W7,∑e:W7⟶v,∑p1:zR v W7,if p1.cons e=(.nil:zR v v) then g ⟨W7,v,e⟩ p1 else 0)-∑W8,∑e:v⟶W8,ac e (g ⟨v,W8,e⟩ .nil)) hs1
    exact(hv v β).trans ((zC λ_ _=>zC λ_ _=>(hP _ _).symm).trans (add_left_cancel ((z5 (·+∑w,∑r,pr r (e0 v β w r)) t1.symm|>.trans t0).trans ((hE' γ v .nil).trans (t9 _).symm))))
  · let g0(a:oX V)(p1:zR v a.1):=∑w,∑q,pr q (e0 v β w ((p1.cons a.2.2).comp q))
    let γ:=(e1 v).symm g0;have hg(a)(p1):e1 v γ a p1=g0 a p1:=z9 (z9 ((e1 v).apply_symm_apply g0) a) p1
    refine⟨γ,(e0 v).injective<|z2 λu p=>(hE' γ u p).trans<|?_⟩
    have t0:=z9 (z9 (s2 (e0 v β)) u) p;dsimp only[Pi.add_apply] at t0
    have h0:(∑w,∑r,pr r (e0 v β w r))=0:=by refine Eq.trans ?_ ((hv v β).symm.trans h);exact zC λ_ _=>zC λ_ _=>hP _ _
    have hz:(if hk:v=u then if p=hk▸.nil then hk▸(0:M.S v) else 0 else 0)=0:=if hk:v=u then by subst hk;exact(s8 rfl).trans (ite_self 0) else s9 hk
    rw[h0,hz,t9] at t0;refine Eq.trans ?_ t0
    exact z6 (·-·) (zC λ_ _=>zC λ_ _=>zC λ_ _=>by split_ifs <;> [exact hg ..;rfl]) (zC λ_ _=>zC λ_ _=>z5 (ac _) (hg ..))
 let qE v:=(dD.p v).quotKerEquivOfSurjective (hdDs v)
 let lE v:=liftQ (ker (dD.p v)) (ev'.p v) λ_=>(hkeq v _).mp
 have hl(v)(β):lE v ((qE v).symm (dD.p v β))=ev'.p v β:=z5 (lE v) ((qE v).symm_apply_apply (Submodule.Quotient.mk β))
 exact⟨az ⟨λv=>(lE v).comp (qE v).symm.toLinearMap,λe y=>let⟨β,aL⟩:=hdDs _ y;aL▸by dsimp;rw[<-dD.C,hl,hl,ev'.C]⟩ λv=>⟨λy1 Q2 h=>by obtain⟨Q8,rfl⟩:=hdDs v y1;obtain⟨Q9,rfl⟩:=hdDs v Q2;exact nJ<|(map_sub (dD.p v) ..).symm.trans<|(hkeq v _).mpr<|(map_sub (ev'.p v) ..).trans (nK ((hl v Q8).symm.trans (h.trans (hl v Q9)))),λm=>⟨dD.p v ((e0 v).symm λu p=>if k:v=u then if p=k▸.nil then k▸m else 0 else 0),(hl v _).trans ((hv v _).trans (by refine Eq.trans ?_ ((eh M.S ac v).2.2 m);exact zC λu _=>zC λp _=>(z5 (M.aP p) (z9 (z9 ((e0 v).apply_symm_apply _) u) p)).trans (hP p _).symm))⟩⟩⟩
lemma fH [zI V][zA V]
  [zB V]{M N:aa K V} (hM:ab M) (j:ab N)
  (c:am N):
  finrank K (b9 (aW M) (aW N))=finrank K (b9 M N):=by
 have:=fp (aQ hM) (aQ j)
 obtain⟨e⟩:=gi j c
 rw[<-Subspace.dual_finrank_eq (K:=K) (V:=b9 (aW M) (aW N)),(n8 (aQ hM) (aQ j)).finrank_eq,(aT e (.refl _)).finrank_eq,<-fI hM j]
lemma js[zI V][zA V][zB V]{M N:aa K V}(hM:ab M)(j:ab N)(e:am M)(c:am N):finrank K (a6 (aW M) (aW N))=finrank K (a6 M N):=by have h1:=dY (aQ hM) (aQ j);have h2:=dY hM j;rw[fs hM e,fs j c,gc,fH hM j c] at h1;omega
def fP(M:aa K V):Prop:=¬b4 M/\∀A B:aa K V,zN (aX M (bo A B))->b4 A\/b4 B
lemma kh(hacyc:oP V)(v:V)(p:zR v v):p= .nil:=by cases p with | nil=>rfl | cons p e=>exact absurd (hacyc v (p.cons e)) (Nat.succ_ne_zero _)
lemma gA {M:aa K V}
  (h1:finrank K (a6 M M)=1):fP M:=by
 refine⟨λhz=>by
   have:=ee (N:=M) hz;rw[oj] at h1;omega,
  λA B ⟨e⟩=>?_⟩
 by_contra h;rw[not_or] at h;obtain⟨hA,hB⟩:=h
 have j:∀{X:aa K V},¬b4 X->a6.id X≠0:=λhX h0=>hX λu=>⟨λx y=>
  (z5 (λk:a6 _ _=>k.p u x) h0).trans (z5 (λk:a6 _ _=>k.p u y) h0).symm⟩
 have hli:LinearIndependent K
   ![(dO A B).comp (cR A B),(er A B).comp (cw A B)]:=
  Fintype.linearIndependent_iff.mpr λc hc i=>by
   fin_cases i
   ·
    exact ou λhc0=>j hA<|a6.ext<|z1 λu=>
    nM λx=>
     have h0:c 0•x+c 1•(0:A.S u)=0:=by rw[Fin.sum_univ_two] at hc;exact z5 Prod.fst (z5 (λk:a6 _ _=>k.p u (x,0)) hc)
     (smul_eq_zero.mp (by rwa [smul_zero,t9] at h0)).resolve_left hc0
   ·
    exact ou λhc0=>j hB<|a6.ext<|z1 λu=>
    nM λy=>
     have h0:c 0•(0:B.S u)+c 1•y=0:=by rw[Fin.sum_univ_two] at hc;exact z5 Prod.snd (z5 (λk:a6 _ _=>k.p u (0,y)) hc)
     (smul_eq_zero.mp (by rwa [smul_zero,t8] at h0)).resolve_left hc0
 have:zF K (a6 M M):= .of_finrank_pos (by omega)
 have:Module.Finite K (a6 (bo A B) (bo A B)):=Module.Finite.equiv (aT e e)
 have hle:=hli.fintype_card_le_finrank
 rw[<-(aT e e).finrank_eq,h1,og] at hle;omega
lemma iT[zD V](c:oP V)(v:V):fP (cx (K:=
  K) v):=
 gA<|by have:Unique (zR v v):=⟨⟨.nil⟩,kh c v⟩;rw[(dW (cx v) v).finrank_eq,Subspace.dual_finrank_eq,cx,Module.finrank_pi,Fintype.card_unique]
def lG(A B:aa K V):aX (ag (bo A B)) (bo (ag A) (ag B)):=
 az ⟨λa=>((dU (dO A B)).p a).prod ((dU (er A B)).p a),
  λe α=>zP ((dU (dO A B)).C e α) ((dU (er A B)).C e α)⟩
  λ_=>⟨λ(α β:_→ₗ[K]K) h=>nM λ⟨x,y⟩=>by
    have hp:(x,y)=(x,0)+(0,y):=zP (t9 x).symm (t8 y).symm
    exact(z5 α hp).trans<|(s5 α _ _).trans<|
     (z6 (· + ·) (z7 (z5 Prod.fst h) x)
      (z7 (z5 Prod.snd h) y)).trans
       ((s5 β _ _).symm.trans (z5 β hp.symm)),
   λ⟨(α:_→ₗ[K]K),(β:_→ₗ[K]K)⟩=>⟨α.coprod β,
    zP (nM λx=>by change α x+β 0=α x;simp)
     (nM λy=>by change α 0+β y=β y;simp)⟩⟩
lemma iS[zI V][zA V][zB V]{M:aa K V}(hM:ab M)(hind:fP M)(j:am M):fP (aW M):=by
 obtain⟨eM⟩:=gi hM j
 refine⟨λhz=>hind.1<|bg eM λu=>⟨λ(α β:_→ₗ[K]K)=>
  nM λz=>by
   have hs:Subsingleton ((aW (ag (aW M))).S ⟨u⟩):=⟨λf1 f2=>oq<|
    z2 λb q=>nM λx=>by
     rw[(hz b.2.1.1).elim x 0];exact(f1.1 b q).map_zero.trans (f2.1 b q).map_zero.symm⟩
   rw[hs.elim z 0,α.map_zero,β.map_zero]⟩,
  λA B ⟨e⟩=>?_⟩
 have c:=bm e (aQ hM)
 have hA:ab A:=λu=>have:=c u;.of_injective ((dO A B).p u)
  λ_ _=>z5 Prod.fst
 have hB:ab B:=λu=>have:=c u;.of_injective ((er A B).p u)
  λ_ _=>z5 Prod.snd
 have hni:=iM e (g6 hM)
 let eP:aX (jK (bo A B)) (bo (jK A) (jK B)):=
  lu ((kV ((iy (lG A B)).trans (m5 _ _)).symm).trans (lG _ _))
 have zT:∀{X:aa K V},ab X->(∀v (f:a6 (cx v) X),f=0)->
   b4 (jK X)->b4 X:=λ{X} hX h0 hz=>
  bg (fN X hX).symm λu=>
   ⟨λ(α β:(ag X).S ⟨u⟩→ₗ[K]K)=>nM λz=>by
    have:∀a b:OppV V,zI (zR a b):=
     λa b=>Fintype.ofEquiv _ (aI a b)
    have:∀a b:OppV (OppV V),zI (zR a b):=
     λa b=>Fintype.ofEquiv _ (aI a b)
    have w:am (ag X):=λa=>by have:Subsingleton (a6 (cx a.1) X):=⟨λf g=>(h0 a.1 f).trans (h0 a.1 g).symm⟩;exact((gs (M:=cx a.1) hX).trans (aT (.refl (ag X)) (hG a.1))).symm.toEquiv.subsingleton
    obtain⟨eD⟩:=gi (fq hX) w
    have hsb:=bg eD (λb=>⟨λ(γ δ:_→ₗ[K]K)=>nM λt=>by
     have ht:Subsingleton ((aW (ag (aW (ag X)))).S ⟨b⟩):=⟨λf1 f2=>
      oq<|z2 λar q=>nM λy=>by
       have:=aQ (fq hX) ar.2.1.1
       have hy:y=0:=(evalEquiv K _).injective
        (nM λφ=>by rw[(hz ar.2.1.1.1).elim φ 0];rfl)
       rw[hy];exact(f1.1 ar q).map_zero.trans (f2.1 ar q).map_zero.symm⟩
     rw[ht.elim t 0];exact γ.map_zero.trans δ.map_zero.symm⟩) ⟨u⟩
    rw[hsb.elim z 0];exact α.map_zero.trans β.map_zero.symm⟩
 exact(hind.2 _ _ ⟨eM.symm.trans ((n9 e).trans eP)⟩).imp
  (zT hA λv f=>a6.ext<|z1 λu=>nM λx=>z5 Prod.fst<|z5 (λk:a6 _ _=>k.p u x) ((hni v).elim ((dO A B).comp f) 0))
  (zT hB λv f=>a6.ext<|z1 λu=>nM λx=>z5 Prod.snd<|z5 (λk:a6 _ _=>k.p u x) ((hni v).elim ((er A B).comp f) 0))
open Classical in
lemma fD [Finite V][zB V]
  {M:aa K V} (_:ab M) (hind:fP M) (aL:¬am M):
  ∃v:V,zN (aX M (aB v)):=by
 cases nonempty_fintype V
 let S:=Finset.univ.filter λw:V=>¬Subsingleton (a6 M (aB (K:=K) w))
 obtain⟨v,hv,ad⟩:=S.exists_min_image (λw=>∑u,card (zR u w))
  (by
   by_contra h;exact aL λw=>not_not.mp λg=>h ⟨w,
   nI ⟨mem_univ w,g⟩⟩)
 obtain⟨φ,hφ⟩:∃ φ:a6 M (aB v),φ≠0:=by by_contra h;exact(nH hv).2 ⟨λa b=>nJ (not_not.mp λg=>h ⟨_,g⟩)⟩
 have a3 {w:V} (p:zR w w):p= .nil:=by
  cases p with | nil=>rfl | cons q a=>
   let pw:ℕ->zR w w:=Nat.rec .nil λ_ r=>r.comp (q.cons a)
   have hl (k):(pw k).length=k*(q.length+1):=by
    induction k with
    | zero=>exact(Nat.zero_mul _).symm
    | succ k ih=>
     change ((pw k).comp (q.cons a)).length=(k+1)*(q.length+1)
     rw[Path.length_comp,ih,Nat.succ_mul];rfl
   exact(not_injective_infinite_finite pw λi j g=>Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) ((hl i).symm.trans ((z5 Path.length g).trans (hl j)))).elim
 obtain⟨x0,hx0⟩:∃x,φ.p v x .nil≠0:=by
  by_contra h
  obtain⟨u,x,p,a0⟩:∃(u:V)(x:M.S u) (p:zR u v),φ.p u x p≠0:=by
   by_contra k;exact hφ<|a6.ext<|z1 λu=>nM λx=>
    z1 λp=>not_not.mp λg=>k ⟨u,x,p,g⟩
  cases p with
  | nil=>exact h ⟨x,a0⟩
  | cons q e=>
   rename_i c
   have hi (w):oM (λr:zR w c=>r.cons e):=
    λ_ _ k=>eq_of_heq (Path.cons.inj k).2.1
   have hc {w1 w2} (a:w1⟶w2) (y:M.S w2) (r:zR w1 c):
     (∑W9:zR w2 v,if a.toPath.comp W9=r.cons e then φ.p w2 y W9 else 0)=
     ∑r2:zR w2 c,
      if a.toPath.comp r2=r then φ.p w2 y (r2.cons e) else 0:=by
    refine((Finset.sum_subset (s₁:=Finset.univ.image λr2:zR w2 c=>r2.cons e)
     (Finset.subset_univ _) λW9 _ hp=>?_).symm.trans
      (Finset.sum_image (f:=λW9=>
      if a.toPath.comp W9=r.cons e then φ.p w2 y W9 else 0)
      λ_ _ _ _ k=>hi w2 k)).trans
     (zC λr2 _=>if_congr ⟨λg=>hi w1 ((a.toPath.comp_cons r2 e).symm.trans g),λg=>(a.toPath.comp_cons r2 e).trans (z5 (·.cons e) g)⟩ rfl rfl)
    cases W9 with
    | nil=>split_ifs <;> [exact not_not.mp λk=>h ⟨y,k⟩;rfl]
    | cons r2 e2=>
     refine t6 λg=>hp ?_
     rcases Path.cons.inj ((a.toPath.comp_cons r2 e2).symm.trans g) with ⟨h1,g2⟩
     cases h1;cases eq_of_heq g2.2
     exact Finset.mem_image_of_mem (λt:zR w2 c=>t.cons e)
      (mem_univ r2)
   exact(ad c<|nI ⟨mem_univ c,λss=>a0<|z9
    (z5 (·.p u x) (ss.elim (⟨λw=>⟨⟨λy r=>φ.p w y (r.cons e),
     λa b=>z1 λr=>z9 ((φ.p w).map_add a b) (r.cons e)⟩,λc' y=>z1 λr=>z9 ((φ.p w).map_smul c' y) (r.cons e)⟩,λa y=>z1 λr=>(z9 (φ.C a y) (r.cons e)).trans (hc a y r)⟩:
     a6 M (aB c)) 0)) q⟩).not_gt
    (Finset.sum_lt_sum (λw _=>Fintype.card_le_of_injective _ (hi w))
     ⟨v,mem_univ v,Fintype.card_lt_of_injective_of_notMem
      (λr:zR v c=>r.cons e) (hi v) (b:= .nil)
      λ⟨_,g⟩=>Nat.succ_ne_zero _ (z5 Path.length g)⟩)
 let sc:=(bu v M).symm ((φ.p v x0 .nil)⁻¹•x0)
 have hsc:φ.comp sc= .id _:=(bu v _).injective<|z1 λp=>by
  change φ.p v (bu v M sc) p=dm .nil p;rw[a3 p];simp only[sc,LinearEquiv.apply_symm_apply,s7]
  exact(inv_mul_cancel₀ hx0).trans (t7 rfl).symm
 let eM:=(fX (ia φ λu y=>⟨_,z5 (·.p u y) hsc⟩) sc hsc).symm
 have hzk:=(hind.2 _ _ ⟨eM⟩).resolve_right λz=>
  one_ne_zero (α:=K) ((t7 rfl).symm.trans (z9 ((z v).elim (dm .nil) 0) .nil))
 exact⟨v,⟨eM.trans<|az (cw ..) λu=>⟨λ_ _ h=>zP ((hzk u).elim ..) h,λy=>⟨(0,y),rfl⟩⟩⟩⟩
structure ax (K V:Type) [Field K][Quiver.{1} V]:Type 2 where
 o:ℤ->aa K V
 d:∀n:ℤ,a6 (o n) (o (n-1))
 dd:∀n:ℤ,(d (n-1)).comp (d n)=0
structure aq (C D:ax K V):Type 1 where
 f:∀n:ℤ,a6 (C.o n) (D.o n)
 C:∀n:ℤ,(D.d n).comp (f n)=(f (n-1)).comp (C.d n)
def a4{F:ℤ->aa K V}{a b:ℤ}(h:a=b):a6 (F a) (F b):=h▸.id (F a)
lemma c6(C:ax K V){a b:ℤ}(h:a=b)(u:V)(y:(C.o a).S u):(C.d b).p u ((a4 (F:=
 C.o) h).p u y)=
  (a4 (F:=C.o) (z5 (· - 1) h)).p u ((C.d a).p u y):=by cases h;rfl
lemma b7{F:ℤ->aa K V}{a b:ℤ}(h:a=b)(u:V)(y:(F b).S u):(a4 (F:=
 F) h).p u ((a4 (F:=F) h.symm).p u y)=y:=by cases h;rfl
def aK(C:ax K V)(n:ℤ):a6 (C.o (n+1)) (C.o n):=(a4 (F:=C.o) (ov n 1)).comp (C.d (n+1))
lemma gQ(C:ax K V)(n:ℤ)(u:V)(x:(C.o (n+1)).S u):(C.d n).p u ((aK C n).p u x)=0:=by
 change (C.d n).p u ((a4 (ov n 1)).p u ((C.d (n+1)).p u x))=0
 have h0:(C.d (n+1-1)).p u ((C.d (n+1)).p u x)=0:=
  z5 (λk:a6 _ _=>k.p u x) (C.dd (n+1))
 rw[c6,h0,t5]
def a5(C:ax K V)(n:ℤ):aa K V:=kZ (M:=C.o (n+1)) (N:=lU (C.d n)) ⟨λu=>((aK C n).p u).codRestrict _ (gQ C n u),λe x=>oq ((aK C n).C e x)⟩
def an {C D:ax K V} (φ:aq C D) (n:ℤ):
  a6 (a5 C n) (a5 D n) where
 p u:=mapQ _ _
  {toFun:=λx=>⟨(φ.f n).p u x.1,ny<|
    (z5 (λk:a6 _ _=>k.p u x.1) (φ.C n)).trans
     (by change (φ.f (n-1)).p u ((C.d n).p u x.1)=0;rw[x.2,t5])⟩
   map_add':=λ_ _=>oq (s5 _ _ _)
   map_smul':=λ_ _=>oq (s7 _ _ _)}
  λ_ ⟨z,hz⟩=>⟨(φ.f (n+1)).p u z,oq<|by
   have hc:∀{a b:ℤ}(h:a=b) (w:(C.o a).S u),
     (φ.f b).p u ((a4 (F:=C.o) h).p u w)=
      (a4 (F:=D.o) h).p u ((φ.f a).p u w):=by rintro _ _ rfl _;rfl
   refine Eq.trans ?_ (z5 ((φ.f n).p u) (z5 Subtype.val hz))
   change _=(φ.f n).p u ((a4 _).p u _);rw[hc]
   exact z5 _ (z5 (λk:a6 _ _=>k.p u z) (φ.C (n+1)))⟩
 C e z:=by
       obtain⟨x,rfl⟩:=oB _ z
       exact z5 (zK _) (oq ((φ.f n).C e x.1))
def cy{C D:ax K V}(φ:aq C D)(ψ:aq D C)(h1:∀m u x,(ψ.f m).p u ((φ.f m).p u x)=x)(h2:∀m u y,(φ.f m).p u ((ψ.f m).p u y)=y)(n:ℤ):aX (a5 C n) (a5 D n):=
 ⟨an φ n,an ψ n,
  λu z=>by
   obtain⟨x,rfl⟩:=oB _ z
   exact z5 (zK _) (oq (h1 n u x.1)),
  λu z=>by
   obtain⟨y,rfl⟩:=oB _ z
   exact z5 (zK _) (oq (h2 n u y.1))⟩
def aH(v:V)(C:ac K V):ax K V:=⟨λn=>cA v (C.o n),λn=>kv v (C.d n),λn=>a6.ext<|z1 λu=>nM λx=>z5 (λk:Hom _ _=>k.p u v x) (C.dd n)⟩
def aJ(v:V){C D:ac K V}(φ:bc C D):aq (aH v C) (aH v D):=⟨λn=>kv v (φ.f n),λn=>a6.ext<|z1 λu=>nM λx=>z5 (λk:Hom _ _=>k.p u v x) (φ.C n)⟩
def b6 (v:V) (C:ac K V) (n:ℤ):
  aX (a5 (aH v C) n) (cA v (ap C n)):=by
 have heq:∀{a b:ℤ}(h:a=b) u x,
   (a4 (F:=(aH v C).o) h).p u x=(ah (F:=C.o) h).p u v x:=by
  rintro _ _ rfl _ _;rfl
 exact⟨⟨λu=>mapQ _ _ LinearMap.id λ_ ⟨x,hx⟩=>
   ⟨x,oq ((heq (ov n 1) u ((C.d (n+1)).p u v x)).symm.trans (z5 Subtype.val hx))⟩,
   λ_ z=>by obtain⟨_,rfl⟩:=oB _ z;rfl⟩,
  ⟨λu=>mapQ _ _ LinearMap.id λ_ ⟨x,hx⟩=>
   ⟨x,oq ((heq (ov n 1) u ((C.d (n+1)).p u v x)).trans (z5 Subtype.val hx))⟩,
   λ_ z=>by obtain⟨_,rfl⟩:=oB _ z;rfl⟩,
  λ_ z=>by obtain⟨_,rfl⟩:=oB _ z;rfl,
  λ_ z=>by obtain⟨_,rfl⟩:=oB _ z;rfl⟩
def dj (s:ℤ) (C:ax K V):ax K V where
 o n:=C.o (n-s)
 d n:=(a4 (F:=C.o) (sub_right_comm n 1 s).symm).comp (C.d (n-s))
 dd n:=a6.ext<|z1 λu=>nM λx=>by
  have h0:(C.d (n-s-1)).p u ((C.d (n-s)).p u x)=0:=
   z5 (λk:a6 _ _=>k.p u x) (C.dd (n-s))
  change (a4 _).p u ((C.d (n-1-s)).p u ((a4 _).p u _))=0
  rw[c6,h0,t5,t5]
def bj (s:ℤ) (C:ax K V) (n:ℤ):
  aX (a5 (dj s C) n) (a5 C (n-s)):=by
 have h1:=(sub_right_comm n 1 s).symm;have h2:n+1-s=n-s+1:=by omega
 have c0 {a b} (h:a=b) (u) (y:(C.o a).S u):
   (a4 (F:=C.o) h).p u y=0↔y=0:=by cases h;rfl
 have hr (u z):(aK (dj s C) n).p u z=
   (aK C (n-s)).p u ((a4 (F:=C.o) h2).p u z):=by
  have c1 {a b} (h:a=b) (w):(a4 (F:=λm=>C.o (m-s)) h).p u w=
    (a4 (F:=C.o) (z5 (· - s) h)).p u w:=by cases h;rfl
  have c2 {a b c} (g:a=b) (k:b=c) (w):
    (a4 (F:=C.o) k).p u ((a4 (F:=C.o) g).p u w)=
    (a4 (F:=C.o) (g.trans k)).p u w:=by cases g;cases k;rfl
  exact(c1 (ov n 1) _).trans<|(c2 _ _ _).trans ((z5 ((a4 (F:=C.o) (ov (n-s) 1)).p u) (c6 C h2 u z)).trans (c2 _ _ _)).symm
 exact az ⟨λu=>mapQ _ _
   ⟨⟨λx=>⟨x.1,(c0 h1 u _).mp x.2⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩
   λ_ h=>let⟨z,hz⟩:=nv h
    nw ⟨(a4 (F:=C.o) h2).p u z,oq ((hr u z).symm.trans (z5 Subtype.val hz))⟩,
  λ_=>nZ λ_=>rfl⟩
  λu=>⟨o0 λ_ _ h=>
    let⟨w,hw⟩:=nv ((nX _).mp h)
    (nX _).mpr<|nw ⟨(a4 (F:=C.o) h2.symm).p u w,oq ((hr u _).trans ((z5 _ (b7 h2 u w)).trans (z5 Subtype.val hw)))⟩,
   nZ λx=>⟨Submodule.Quotient.mk ⟨x.1,(c0 h1 u _).mpr x.2⟩,rfl⟩⟩
open scoped Classical in
def ba(k:ℤ)(M:aa K V):ax K V:=
 ⟨λn=>if n=k then M else mD,λ_=>0,λ_=>rfl⟩
def cp (k:ℤ) (M:aa K V):
  aX (a5 (ba k M) k) M:=by
 classical
 have hk:(ba k M).o k=M:=t7 rfl
 have h0 (u):Subsingleton (((ba k M).o (k+1)).S u):=by dsimp[ba];rw[if_neg (by omega)];exact⟨λ_ _=>rfl⟩
 let out:a6 ((ba k M).o k) M:=hk.symm▸a6.id ((ba k M).o k)
 have ob (u):oN (out.p u):=by dsimp only[out];generalize (ba k M).o k=X at hk;subst hk;exact oi
 exact az ⟨λu=>liftQ _ ((out.p u).comp (Submodule.subtype _)) λ_ ⟨z,hz⟩=>by
   rw[(h0 u).elim z 0,t5] at hz;exact(z5 (out.p u) (z5 Subtype.val hz)).symm.trans (t5 _),
  λe x=>Quotient.inductionOn' x λx=>out.C e x.1⟩
  λu=>⟨λx y=>Quotient.inductionOn₂' x y λ_ _ h=>(nX _).mpr
    ⟨0,oq ((t5 _).trans (nK ((ob u).1 h)).symm)⟩,
   λm=>let⟨x,hx⟩:=(ob u).2 m;⟨Submodule.Quotient.mk ⟨x,rfl⟩,hx⟩⟩
lemma dv(k n:ℤ)(h:n≠k)(M:aa K V):b4 (a5 (ba k M) n):=
  λu=>by
 classical have s:Subsingleton (((ba k M).o n).S u):=by simp[ba,h,mD];infer_instance
 exact⟨o0 λx y=>z5 _ (oq (s.elim x.1 y.1))⟩
def au [zI V][zA V] (C:ax K V):ax K V where
 o n:=bo (em (C.o n)) (cH (C.o (n-1)))
 d n:=⟨λu=>⟨⟨λx=>
   (λW5 p=>(C.d n).p W5 (x.1 W5 p)+(aC (C.o (n-1))).p u x.2 W5 p,
    λa p=>-(C.d (n-1)).p a.2.1 (x.2 a p)),
  λx y=>zP (z2 λW5 p=>by
     exact(z6 (· + ·) (s5 ((C.d n).p W5) (x.1 W5 p) (y.1 W5 p))
      (z9 (z9 (s5 ((aC (C.o (n-1))).p u) x.2 y.2) W5) p)).trans
      (add_add_add_comm _ _ _ _))
   (z2 λa p=>by
     change -(C.d _).p _ (x.2 a p+y.2 a p)= -_ + -_;rw[s5,neg_add])⟩,
  λc x=>zP (z2 λW5 p=>by
     exact(z6 (· + ·) (s7 ((C.d n).p W5) c (x.1 W5 p))
      (z9 (z9 (s7 ((aC (C.o (n-1))).p u) c x.2) W5) p)).trans
      (smul_add c _ _).symm)
   (z2 λa p=>by
     change -(C.d _).p _ (c•x.2 a p)=c•-_;rw[s7,smul_neg])⟩,
  λ_ _=>rfl⟩
 dd n:=a6.ext<|z1 λu=>nM λx=>zP
  (z2 λW5 p=>by
   change (C.d (n-1)).p W5 (_+_)+_=0
   have hdd:(C.d (n-1)).p W5 ((C.d n).p W5 (x.1 W5 p))=0:=
     z5 (λk:a6 _ _=>k.p W5 (x.1 W5 p)) (C.dd n)
   rw[s5,hdd,
     t8,bx]
   have hn:(aC (C.o (n-1-1))).p u (λa q=>-((C.d (n-1)).p a.2.1 (x.2 a q))) W5 p=
      -((aC (C.o (n-1-1))).p u (λa q=>(C.d (n-1)).p a.2.1 (x.2 a q)) W5 p):=
     z9 (z9 (((aC (C.o (n-1-1))).p u).map_neg λa q=>(C.d (n-1)).p a.2.1 (x.2 a q)) W5) p
   exact(z5 (_ + ·) hn).trans (oy _))
  (z2 λa p=>by
   change -(C.d _).p _ (-_)=0;rw[r3,neg_neg]
   exact z5 (λk:a6 _ _=>k.p a.2.1 (x.2 a p)) (C.dd (n-1)))
def dQ [zI V][zA V]{C D:ax K V}
  (φ:aq C D):aq (au C) (au D) where
 f n:=⟨λ_=>
  {toFun:=λx=>(λW5 p=>(φ.f n).p W5 (x.1 W5 p),
     λa p=>(φ.f (n-1)).p a.2.1 (x.2 a p))
   map_add':=λ_ _=>zP (z2 λ_ _=>s5 _ _ _)
    (z2 λ_ _=>s5 _ _ _)
   map_smul':=λ_ _=>zP (z2 λ_ _=>s7 _ _ _)
    (z2 λ_ _=>s7 _ _ _)},λ_ _=>rfl⟩
 C n:=a6.ext<|z1 λu=>nM λx=>zP
  (z2 λW5 p=>by
   change (D.d n).p W5 _+_=(φ.f (n-1)).p W5 (_+_)
   rw[s5];exact z6 (· + ·)
    (z5 (λk:a6 _ _=>k.p W5 (x.1 W5 p)) (φ.C n))
    (bx (φ.f (n-1)) u x.2 W5 p).symm)
  (z2 λa p=>by
   change -(D.d (n-1)).p a.2.1 _=(φ.f (n-1-1)).p a.2.1 (-_)
   rw[r3];exact z5 Neg.neg
    (z5 (λk:a6 _ _=>k.p a.2.1 (x.2 a p)) (φ.C (n-1))))
lemma dF [zI V][zA V]
  (s:ℤ) (C:ax K V) (n:ℤ):
  zN (aX (a5 (au (dj s C)) n) (a5 (dj s (au C)) n)):=by
 have e (m:ℤ):=(sub_right_comm m 1 s).symm
 have c0 {a b} (h:a=b) (u) (x:((au C).o a).S u):
   (a4 (F:=(au C).o) h).p u x=(λW5 p=>(a4 (F:=C.o) h).p W5 (x.1 W5 p),
    λar p=>(a4 (F:=C.o) (z5 (· - 1) h)).p ar.2.1 (x.2 ar p)):=by cases h;rfl
 have c1 {a b} (h:a=b) (u g W5 p):(aC (C.o b)).p u
   (λar q=>(a4 (F:=C.o) h).p ar.2.1 (g ar q)) W5 p=
   (a4 (F:=C.o) h).p W5 ((aC (C.o a)).p u g W5 p):=by cases h;rfl
 have w {a b c} (g:a=b) (k:b=c) (u) (x:(C.o a).S u):
   (a4 (F:=C.o) k).p u ((a4 g).p u x)=(a4 (g.trans k)).p u x:=by
  cases g;cases k;rfl
 let F {a b:ℤ->ℤ} (k:∀m,a m=b m) (m):
   a6 (bo (em (C.o (m-s))) (cH (C.o (a m)))) (bo (em (C.o (m-s))) (cH (C.o (b m)))):=
  ⟨λ_=>⟨⟨λx=>(x.1,λar p=>(a4 (F:=C.o) (k m)).p ar.2.1 (x.2 ar p)),
   λx y=>zP rfl (z2 λar p=>s5 ((a4 (F:=C.o) (k m)).p ar.2.1) (x.2 ar p) (y.2 ar p))⟩,
   λc x=>zP rfl (z2 λar p=>s7 ((a4 (F:=C.o) (k m)).p ar.2.1) c (x.2 ar p))⟩,λ_ _=>rfl⟩
 let fw:aq (au (dj s C)) (dj s (au C)):=
  ⟨F λm=>(e m).symm,λm=>a6.ext<|z1 λu=>nM λx=>
   (c0 (e m) u (((au C).d (m-s)).p u _)).trans<|zP
    (z2 λW5 p=>
     (s5 ((a4 (F:=C.o) (e m)).p W5) _ _).trans<|
      z5 ((a4 (F:=C.o) (e m)).p W5 ((C.d (m-s)).p W5 (x.1 W5 p)) + ·)
       ((z5 ((a4 (F:=C.o) (e m)).p W5)
        (c1 (e m).symm u x.2 W5 p)).trans
         (b7 (F:=C.o) (e m) W5 ((aC (C.o (m-1-s))).p u x.2 W5 p))))
    (z2 λar p=>by
     have j:z5 (· - 1) (e m)=(z5 (· - 1) (e m).symm).symm:=rfl
     have hL:((a4 (F:=C.o) (z5 (· - 1) (e m))).p ar.2.1)
       (-((C.d (m-s-1)).p ar.2.1 (((a4 (F:=C.o) (e m).symm).p ar.2.1) (x.2 ar p))))=
       -((C.d (m-1-s)).p ar.2.1 (x.2 ar p)):=
      (r3 ((a4 (F:=C.o) (z5 (· - 1) (e m))).p ar.2.1) _).trans<|
       z5 Neg.neg<|
        (z5 ((a4 (F:=C.o) (z5 (· - 1) (e m))).p ar.2.1) (c6 C (e m).symm ar.2.1 (x.2 ar p))).trans<|
        j▸b7 (F:=C.o) (z5 (· - 1) (e m)) ar.2.1 ((C.d (m-1-s)).p ar.2.1 (x.2 ar p))
     have hR:((a4 (F:=C.o) (e (m-1)).symm).p ar.2.1)
       (-((a4 (F:=C.o) (e (m-1))).p ar.2.1 ((C.d (m-1-s)).p ar.2.1 (x.2 ar p))))=
       -((C.d (m-1-s)).p ar.2.1 (x.2 ar p)):=
      (r3 ((a4 (F:=C.o) (e (m-1)).symm).p ar.2.1) _).trans<|z5 Neg.neg<|b7 (F:=C.o) (e (m-1)).symm ar.2.1 ((C.d (m-1-s)).p ar.2.1 (x.2 ar p))
     exact hL.trans hR.symm)⟩
 have hl (m u x):(F e m).p u ((fw.f m).p u x)=x:=
  zP rfl (z2 λ_ _=>w ..)
 have hr (m u y):(fw.f m).p u ((F e m).p u y)=y:=
  zP rfl (z2 λ_ _=>w ..)
 exact⟨cy fw ⟨F e,λm=>a6.ext<|z1 λu=>nM λy=>by
  have hc:((dj s (au C)).d m).p u ((fw.f m).p u ((F e m).p u y))=
    (fw.f (m-1)).p u (((au (dj s C)).d m).p u ((F e m).p u y)):=
   z5 (λk:a6 _ _=>k.p u ((F e m).p u y)) (fw.C m)
  rw[hr m u y] at hc
  exact(hl (m-1) u _).symm.trans (z5 ((F e (m-1)).p u) hc.symm)⟩ hl hr n⟩
lemma ii [zI V][zA V]
  (C:ax K V) (n:ℤ) (u:V) (f1:(em (C.o (n+1))).S u)
  (f2:(cH (C.o (n+1-1))).S u):
  (aK (au C) n).p u (f1,f2)=
   (λW5 p=>(aK C n).p W5 (f1 W5 p)+(aC (C.o n)).p u
     (λa q=>(a4 (F:=C.o) (ov n 1)).p a.2.1 (f2 a q)) W5 p,
    λa q=>-(C.d n).p a.2.1 ((a4 (F:=C.o) (ov n 1)).p a.2.1 (f2 a q))):=
 have c0:∀{a b}(h:a=b) (x:((au C).o a).S u),
   (a4 (F:=(au C).o) h).p u x=
     (λW5 p=>(a4 (F:=C.o) h).p W5 (x.1 W5 p),
      λa q=>(a4 (F:=C.o) (z5 (· - 1) h)).p a.2.1 (x.2 a q)):=by
  rintro _ _ rfl _;rfl
 (c0 (ov n 1) _).trans<|zP
  (z2 λ_ _=>(s5 ..).trans (z5 (_ + ·) (bx ..)))
  (z2 λ_ _=>(r3 ..).trans (z5 Neg.neg (c6 ..).symm))
lemma dE [zI V][zA V]
  (C:ax K V) (m:ℤ) (u:V) (gf:(cH (C.o m)).S u)
  (hk:∀a q,(C.d m).p a.2.1 (gf a q)=0) (W5:V) (p:zR W5 u):
  (aC (a5 C m)).p u (λa q=>Submodule.Quotient.mk ⟨gf a q,hk a q⟩) W5 p=
   Submodule.Quotient.mk ⟨(aC (C.o m)).p u gf W5 p,
    (bx (C.d m) u gf W5 p).trans<|by
     let k:(cH (C.o (m-1))).S u:=λa q=>(C.d m).p a.2.1 (gf a q)
     have j:k=0:=z2 λa q=>hk a q
     change (aC (C.o (m-1))).p u k W5 p=0;rw[j,t5];rfl⟩:=by
 let c:ker ((C.d m).p W5)→ₗ[K](a5 C m).S W5:=
  zK (range (((aK C m).p W5).codRestrict ((C.d m).p W5).ker (gQ C m W5)))
 let F1 (W7:V) (e:W7⟶W5):ker ((C.d m).p W5):=
  ⟨gf ⟨W7,W5,e⟩ (e.toPath.comp p),hk ⟨W7,W5,e⟩ (e.toPath.comp p)⟩
 let F2 (W8:V) (e:W5⟶W8):ker ((C.d m).p W5):=
  ⟨(C.o m).act e (gf ⟨W5,W8,e⟩ p),((C.d m).C e _).trans ((z5 _ (hk ⟨W5,W8,e⟩ p)).trans (t5 _))⟩
 have h1:(∑W7:V,∑e:W7⟶W5,c (F1 W7 e))=c (∑W7,∑e,F1 W7 e):=
  (zC λW7 _=>(s6 c (F1 W7) univ).symm).trans (s6 c (λW7=>∑e,F1 W7 e) univ).symm
 have h2:(∑W8:V,∑e:W5⟶W8,c (F2 W8 e))=c (∑W8,∑e,F2 W8 e):=
  (zC λW8 _=>(s6 c (F2 W8) univ).symm).trans (s6 c (λW8=>∑e,F2 W8 e) univ).symm
 change (∑W7,∑e,c (F1 W7 e))-(∑W8,∑e,c (F2 W8 e))=c _
 rw[h1,h2,<-r4 c]
 exact z5 c<|oq<|z6 (· - ·)
  ((Submodule.coe_sum _ _ _).trans (zC λW7 _=>Submodule.coe_sum _ (F1 W7) _))
  ((Submodule.coe_sum _ _ _).trans (zC λW8 _=>Submodule.coe_sum _ (F2 W8) _))
def kJ [zI V][zA V]
   (C:ax K V) (n:ℤ):a6 (a5 (au C) n) (aW (a5 C (n-1))):=
 have e1:=ov n 1;have e2:=ox n 1
 have mk0 {u}{x:ker ((C.d (n-1)).p u)}
    (h:∃y,(C.d n).p u y=x.1):
    (Submodule.Quotient.mk x:(a5 C (n-1)).S u)=0:=
   let⟨y,hy⟩:=h
   (nW _).mpr<|nw ⟨(a4 (F:=C.o) e2.symm).p u y,oq<|(z5 _ (c6 C e2.symm u y)).trans<|(b7 (F:=C.o) (z5 (· - 1) e2) u _).trans hy⟩
 let toT (u:V):ker (((au C).d n).p u)→ₗ[K](aW (a5 C (n-1))).S u:=
   ⟨⟨λz=>⟨λa q=>Submodule.Quotient.mk ⟨z.1.2 a q,
      neg_eq_zero.mp (z9 (z9 (Prod.mk.inj z.2).2 a) q)⟩,
     z2 λW5 p=>
      (dE C (n-1) u z.1.2
       (λa q=>neg_eq_zero.mp (z9 (z9 (Prod.mk.inj z.2).2 a) q))
       W5 p).trans<|mk0 ⟨-z.1.1 W5 p,(r3 _ _).trans<|add_eq_zero_iff_neg_eq.mp (z9 (z9 (Prod.mk.inj z.2).1 W5) p)⟩⟩,
    λ_ _=>oq<|z2 λ_ _=>rfl⟩,
    λ_ _=>oq<|z2 λ_ _=>rfl⟩
 let bd (u:V):=range
   (((aK (au C) n).p u).codRestrict (((au C).d n).p u).ker (gQ (au C) n u))
 have hvan (u:V):bd u<=ker (toT u):=λ_ h=>by
   obtain⟨w,hw⟩:=nv h
   have h2:=(Prod.mk.inj ((ii C n u w.1 w.2).symm.trans
    (z5 Subtype.val hw))).2
   exact oq<|z2 λa q=>mk0
    ⟨-(a4 (F:=C.o) e1).p a.2.1 (w.2 a q),(((C.d n).p a.2.1).map_neg _).trans (z9 (z9 h2 a) q)⟩
 ⟨λu=>liftQ (bd u) (toT u) (hvan u),λ_=>nZ λ_=>rfl⟩
lemma bV [zI V][zA V]
  [zD V] (C:ax K V) (n:ℤ) (aM:ab (a5 C n)):
  zN (aX (a5 (au C) n) (bo (gk (a5 C n)) (aW (a5 C (n-1))))):=by
 have:=λu v:V=>p5 (zR u v)
 have e1:=ov n 1;have e2:=ox n 1
 choose sH hsH using λm u=>ku (oB (range (((aK C m).p u).codRestrict ((C.d m).p u).ker (gQ C m u))))
 choose sD hsD using λm u=>ku (LinearMap.surjective_rangeRestrict ((C.d m).p u))
 have hsHa (m u z):Submodule.Quotient.mk (sH m u z)=z:=z7 (hsH m u) z
 have hsDa (m u z):((C.d m).p u).rangeRestrict (sD m u z)=z:=
  z7 (hsD m u) z
 have hbd:=ii C n
 have mkB {m u}{x y:ker ((C.d m).p u)}:
    (zK _ x:(a5 C m).S u)=Submodule.Quotient.mk y↔∃w,(aK C m).p u w=x.1-y.1:=
  (nX _).trans<|LinearMap.mem_range.trans ⟨λ⟨w,h⟩=>⟨w,z5 Subtype.val h⟩,λ⟨w,h⟩=>⟨w,oq h⟩⟩
 have dB {u x}:(∃w,(aK C (n-1)).p u w=x)↔∃y,(C.d n).p u y=x:=
  ⟨λ⟨w,h⟩=>⟨(a4 (F:=C.o) e2).p u w,(c6 C e2 u w).trans h⟩,
   λ⟨y,h⟩=>⟨(a4 (F:=C.o) e2.symm).p u y,
     (z5 _ (c6 C e2.symm u y)).trans<|
       ((by
         rintro _ _ _ rfl rfl _;rfl:∀{a b c}(g:a=b) (k:b=c) (z:(C.o a).S u),
         (a4 (F:=C.o) k).p u ((a4 (F:=C.o) g).p u z)=
         (a4 (F:=C.o) (g.trans k)).p u z) _ _ _).trans h⟩⟩
 let k0 {u} (f:(em (C.o n)).S u) (hf:∀W5 p,(C.d n).p W5 (f W5 p)=0):
    ker (((au C).d n).p u):=
  ⟨(f,0),zP (z2 λW5 p=>by
      change (C.d n).p W5 _+(aC _).p u 0 W5 p=0;rw[hf,t5,t8];rfl)
    (z2 λa p=>by
      change -((C.d (n-1)).p a.2.1 0)=0;rw[t5,neg_zero])⟩
 let lF (u):(em (a5 C n)).S u→ₗ[K]ker (((au C).d n).p u):=
  ⟨⟨λf=>k0 (λW5 p=>(sH n W5 (f W5 p)).1) λ_ _=>(sH n _ _).2,
    λf1 f2=>oq<|zP (z2 λW5 p=>z5 Subtype.val (s5 (sH n W5) (f1 W5 p) (f2 W5 p))) (t8 0).symm⟩,
   λc f=>oq<|zP (z2 λW5 p=>z5 Subtype.val (s7 (sH n W5) c (f W5 p))) (smul_zero c).symm⟩
 have hmk (u f hf):(zK _ (k0 (u:=u) f hf):(a5 (au C) n).S u)=
    Submodule.Quotient.mk (lF u λW5 p=>Submodule.Quotient.mk ⟨f W5 p,hf W5 p⟩):=by
  choose w hw using λW5 p=>mkB.mp (hsHa n W5 (Submodule.Quotient.mk ⟨f W5 p,hf W5 p⟩)).symm
  exact(nX _).mpr<|nw
    ⟨(w,0),oq<|(hbd u w 0).trans<|zP
      (z2 λW5 p=>by
        let z1:(cH (C.o n)).S u:=
          λa _=>(a4 (F:=C.o) e1).p a.2.1 0
        have a3:z1=0:=z2 λ_ _=>t5 _
        change (aK C n).p W5 (w W5 p)+(aC (C.o n)).p u z1 W5 p=f W5 p-(sH n W5 _).1
        rw[a3,t5];exact(t9 _).trans (hw W5 p))
      (z2 λa q=>by
        change -((C.d n).p a.2.1 ((a4 (F:=C.o) e1).p a.2.1 0))=(0:(C.o (n-1)).S a.2.1)-0
        rw[t5,t5,neg_zero,sub_self])⟩
 let ιH:a6 (gk (a5 C n)) (a5 (au C) n):=
  ⟨λu=>liftQ _ ((zK _).comp (lF u)) λ_ hmr=>by
    obtain⟨g,rfl⟩:=nv hmr
    let gf:(cH (C.o n)).S u:=λa q=>(sH n a.2.1 (g a q)).1
    have a0 (W5 p):(C.d n).p W5 ((aC (C.o n)).p u gf W5 p)=0:=
      (bx (C.d n) u gf W5 p).trans<|by
        let dg:(cH (C.o (n-1))).S u:=λa q=>(C.d n).p a.2.1 (gf a q)
        have aL:dg=0:=z2 λa q=>(sH n a.2.1 (g a q)).2;change (aC (C.o (n-1))).p u dg W5 p=0;rw[aL,t5];rfl
    have heq:(lF u) ((aC (a5 C n)).p u g)=
        (lF u) (λW5 p=>Submodule.Quotient.mk ⟨(aC (C.o n)).p u gf W5 p,a0 W5 p⟩):=
      z5 (lF u)<|z2 λW5 p=>by
        have hg:g=λa q=>Submodule.Quotient.mk ⟨gf a q,(sH n a.2.1 (g a q)).2⟩:=
          z2 λa q=>(hsHa n a.2.1 (g a q)).symm
        exact(z5 (λk=>(aC (a5 C n)).p u k W5 p) hg).trans (dE C n u gf (λa q=>(sH n a.2.1 (g a q)).2) W5 p)
    change zK _ (lF u ((aC (a5 C n)).p u g))=0
    rw[heq];refine(hmk u _ a0).symm.trans<|
      (nW _).mpr<|nw
        ⟨(0,λa q=>(a4 (F:=C.o) e1.symm).p a.2.1 (gf a q)),
          oq<|(hbd u 0 _).trans<|zP
           (z2 λW5 p=>by
            change (aK C n).p W5 0+(aC (C.o n)).p u
             (λa q=>(a4 e1).p a.2.1 ((a4 e1.symm).p a.2.1 (gf a q)))
             W5 p=(aC (C.o n)).p u gf W5 p
            simp only[t5,t8,b7])
           (z2 λa q=>by
            change -((C.d n).p a.2.1 ((a4 e1).p a.2.1 ((a4 e1.symm).p a.2.1 (gf a q))))=0
            rw[b7,(sH n a.2.1 (g a q)).2,neg_zero])⟩,
   λ_=>nZ λ_=>(hmk _ _ λ_ _=>(sH n _ _).2).trans<|z5 (zK _ ∘ lF _) (z2 λ_ _=>hsHa n _ _)⟩
 let πT:=kJ C n
 have j (u:V):∀w,ιH.p u w=0->w=0:=
  nZ λ_ hf=>
    let⟨⟨w1,w2⟩,hw⟩:=nv ((nW _).mp hf)
    let⟨h1,h2⟩:=Prod.mk.inj ((hbd u w1 w2).symm.trans (z5 Subtype.val hw))
    (nW _).mpr (nw
      ⟨λa q=>Submodule.Quotient.mk ⟨(a4 (F:=C.o) e1).p a.2.1 (w2 a q),
        neg_eq_zero.mp (z9 (z9 h2 a) q)⟩,z2 λW5 p=>
        (dE C n u (λa q=>(a4 (F:=C.o) e1).p a.2.1 (w2 a q)) (λa q=>neg_eq_zero.mp (z9 (z9 h2 a) q)) W5 p).trans<|
        (mkB.mpr ⟨-w1 W5 p,by
          have b1:(aK C n).p W5 (w1 W5 p) +
            (aC (C.o n)).p u (λa q=>(a4 e1).p a.2.1 (w2 a q)) W5 p=(sH n W5 _).1:=
           z9 (z9 h1 W5) p
          rw[r3,eq_sub_of_add_eq b1];abel⟩).trans (hsHa n W5 _)⟩)
 obtain⟨r,hr⟩:=kO aM ιH (λu x y h=>nJ<|j u (x-y) ((r4 (ιH.p u) x y).trans (nK h))) (.id _)
 have hri (u x):r.p u (ιH.p u x)=x:=z5 (λk:a6 _ _=>k.p u x) hr
 exact⟨az ⟨λu=>(r.p u).prod (πT.p u),λe z=>zP (r.C e z) (πT.C e z)⟩
  λu=>⟨λa b h=>nJ<|by
      obtain⟨h1,h2⟩:=Prod.mk.inj ((r4 _ a b).trans (nK h))
      obtain⟨⟨⟨f,g⟩,hfg⟩,he⟩:=oB _ (a-b)
      have b0:πT.p u (Submodule.Quotient.mk ⟨(f,g),hfg⟩)=0:=
        (z5 (πT.p u) he).trans h2
      choose y hy using λa q=>dB.mp<|mkB.mp (z9 (z9 (z5 Subtype.val b0) a) q)
      have hy' (a q):(C.d n).p a.2.1 (y a q)=g a q:=(hy a q).trans (sub_zero _)
      have ad (W5 p):(C.d n).p W5 (f W5 p+(aC (C.o n)).p u y W5 p)=0:=by rw[s5,bx (C.d n) u y W5 p,show(λa q=>(C.d n).p a.2.1 (y a q))=g from z2 λa q=>hy' a q];exact z9 (z9 (Prod.mk.inj hfg).1 W5) p
      have hx:ιH.p u (Submodule.Quotient.mk λW5 p=>Submodule.Quotient.mk
          ⟨f W5 p+(aC (C.o n)).p u y W5 p,ad W5 p⟩)=a-b:=
        (hmk u _ _).symm.trans<|he▸(nX _).mpr (nw
          ⟨(0,λa q=>(a4 (F:=C.o) e1.symm).p _ (y a q)),
           oq<|(hbd u 0 _).trans<|zP
            (z2 λW5 p=>by
             change (aK C n).p W5 0+(aC (C.o n)).p u
              (λa q=>(a4 e1).p a.2.1 ((a4 e1.symm).p a.2.1 (y a q)))
              W5 p=f W5 p+(aC (C.o n)).p u y W5 p-f W5 p
             simp only[t5,t8,b7,add_sub_cancel_left])
            (z2 λa q=>by
             change -((C.d n).p a.2.1 ((a4 e1).p a.2.1 ((a4 e1.symm).p a.2.1 (y a q))))=0-g a q
             rw[b7,hy',zero_sub])⟩)
      exact hx.symm.trans ((z5 (ιH.p u) ((hri u _).symm.trans ((z5 (r.p u) hx).trans h1))).trans (ιH.p u).map_zero),
    λ⟨x,t⟩=>by
      let tf:(cH (C.o (n-1))).S u:=λa q=>(sH (n-1) a.2.1 (t.1 a q)).1
      have hts:t.1=λa q=>
          Submodule.Quotient.mk ⟨tf a q,(sH (n-1) a.2.1 (t.1 a q)).2⟩:=
        z2 λa q=>(hsHa (n-1) a.2.1 (t.1 a q)).symm
      choose y hy using λW5 p=>dB.mp<|mkB.mp<|
        (dE C (n-1) u tf (λa q=>(sH (n-1) a.2.1 (t.1 a q)).2) W5 p).symm.trans<|
        (z5 (λk=>(aC (a5 C (n-1))).p u k W5 p) hts.symm).trans (z9 (z9 t.2 W5) p)
      let z:(a5 (au C) n).S u:=Submodule.Quotient.mk
        ⟨(λW5 p=>-sD n W5 ⟨(aC (C.o (n-1))).p u tf W5 p,
           nw ⟨y W5 p,(hy W5 p).trans (sub_zero _)⟩⟩,tf),
          zP (z2 λW5 p=>by
           change (C.d n).p W5 (-_)+_=0;rw[r3]
           exact neg_add_eq_zero.mpr (z5 Subtype.val (hsDa n W5 _)))
          (z2 λa q=>neg_eq_zero.mpr (sH (n-1) a.2.1 (t.1 a q)).2)⟩
      have hπi:∀w,πT.p u (ιH.p u w)=0:=nZ λ_=>oq rfl
      have hπz:πT.p u z=t:=oq hts.symm
      exact⟨z+ιH.p u (x-r.p u z),
        zP
          (by
            change r.p u (z+ιH.p u (x-r.p u z))=x
            rw[s5,hri,add_sub_cancel])
          (by
            change πT.p u (z+ιH.p u (x-r.p u z))=t
            rw[s5,hπi,t9,hπz])⟩⟩⟩
def fQ(C D:ax K V):Prop:=∀n:ℤ,Subsingleton (a6 (a5 C n) (a5 D n))/\Subsingleton (b9 (a5 C n) (a5 D (n+1)))
lemma fe{A B C:Type*}[y0 A][y0 B][y0 C][t4 K A][t4 K B][t4 K C]{f:A→ₗ[K]B}{g:B→ₗ[K]C}(hf:oM f)(hx:oK f g)(hg:oL g):Subsingleton B↔Subsingleton A/\Subsingleton C:=
 ⟨λ_=>⟨hf.subsingleton,hg.subsingleton⟩,λ⟨hA,hC⟩=>⟨λx y=>nJ<|by
  obtain⟨a,ha⟩:=(hx (x-y)).mp (hC.elim _ 0);rw[<-ha,hA.elim a 0,t5]⟩⟩
lemma iF(A B:aa K V):kt (dO A B) (cw A B):=⟨λ_ _ _=>z5 Prod.fst,λ_ b=>⟨(0,b),rfl⟩,λ_ ⟨a,_⟩=>⟨λh=>⟨a,zP rfl h.symm⟩,λ⟨_,h⟩=>(z5 Prod.snd h).symm⟩⟩
lemma iR {M1 M2 N1 N2:aa K V}:
  Subsingleton (a6 (bo M1 M2) (bo N1 N2))↔
   Subsingleton (a6 M1 N1)/\Subsingleton (a6 M1 N2)/\
   Subsingleton (a6 M2 N1)/\Subsingleton (a6 M2 N2):=by
 have hl:∀M A B:aa K V,Subsingleton (a6 M (bo A B))↔
   Subsingleton (a6 M A)/\Subsingleton (a6 M B):=λM A B=>
  let⟨_,_,h1,h2,_⟩:=bk M (iF A B)
  fe h1 h2 λφ=>⟨(er A B).comp φ,rfl⟩
 have⟨_,h1,h2,_⟩:=ak (iF M1 M2) (bo N1 N2)
 rw[fe h1 h2 λφ=>⟨φ.comp (cR M1 M2),rfl⟩,hl,hl,and_comm (a:=_/\_),and_assoc]
lemma i7 {M1 M2 N1 N2:aa K V}:
  Subsingleton (b9 (bo M1 M2) (bo N1 N2))↔
   Subsingleton (b9 M1 N1)/\Subsingleton (b9 M1 N2)/\
   Subsingleton (b9 M2 N1)/\Subsingleton (b9 M2 N2):=by
 have hl:∀M A B:aa K V,Subsingleton (b9 M (bo A B))↔
   Subsingleton (b9 M A)/\Subsingleton (b9 M B):=λM A B=>
  let⟨_,_,_,_,_,_,e,c⟩:=bk M (iF A B)
  fe (λx y h=>by
   have:c7 (.id M) (cR A B) (c7 (.id M) (dO A B) (x-y))=0:=by rw[r4,h,sub_self,t5]
   obtain⟨z,hz⟩:=oB _ (x-y)
   exact nJ (hz▸this)) e c
 have⟨_,_,_,_,_,e,c⟩:=ak (iF M1 M2) (bo N1 N2)
 rw[fe (λx y h=>by
   have h0:c7 (er M1 M2) (.id _) (c7 (cw M1 M2) (.id _) (x-y))=0:=
    by rw[r4,h,sub_self,t5]
   obtain⟨z,hz⟩:=oB _ (x-y)
   exact nJ (hz▸h0)) e c,hl,hl,and_comm (a:=_/\_),and_assoc]
lemma fF [zI V][zA V]
  [zD V]{C D:ax K V}
  (hC:∀n,ab (a5 C n)) (hD:∀n,ab (a5 D n)):
  fQ (au C) (au D)↔fQ C D:=by
 classical
 have:=λu v:V=>p5 (zR u v)
 have sb:∀{E:Type 1}[y0 E][t4 K E][zF K E]
    {F:Type 1}[y0 F][t4 K F][zF K F],
    (finrank K E:ℤ)=finrank K F->(Subsingleton E↔Subsingleton F):=
  λ{E} _ _ _ {F} _ _ _ h=>by rw[<-Module.finrank_zero_iff (R:=K) (M:=E),<-Module.finrank_zero_iff (R:=K) (M:=F)];omega
 have zNT:∀P {U:aa K V},ab U->Subsingleton (a6 (gk P) (aW U)):=λP {U} hU=>
  ⟨λf g=>nJ<|a6.ext<|z1 λu=>nM<|
    nZ λy=>by
      let φ:=(f-g).comp (jz (aC P))
      let j W5 (x:P.S W5):a6 (cx W5) (em P):=
       ⟨λ_=>⟨⟨λα W6 r=>if h:W5=W6 then α (h▸r)•(h▸x) else 0,
         λa b=>z2 λW6 r=>by
           by_cases h:W5=W6
           ·
             subst h;exact(s8 (rfl:W5=W5)).trans
              (add_smul (a r) (b r) x |>.trans<|z6 (· + ·)
               (s8 (rfl:W5=W5):(if h:W5=W5 then a (h▸r)•(h▸x) else (0:P.S W5))=_).symm
               (s8 (rfl:W5=W5):(if h:W5=W5 then b (h▸r)•(h▸x) else (0:P.S W5))=_).symm)
           ·
             exact(s9 h).trans ((t9 (0:P.S W6)).symm.trans<|
              z6 (· + ·)
               (s9 h:(if h:W5=W6 then a (h▸r)•(h▸x) else (0:P.S W6))=0).symm
               (s9 h:(if h:W5=W6 then b (h▸r)•(h▸x) else (0:P.S W6))=0).symm)⟩,
         λc a=>z2 λW6 r=>by
           by_cases h:W5=W6
           ·
             subst h;exact(s8 (rfl:W5=W5)).trans
              ((mul_smul c (a r) x).trans<|z5 (c • ·)
               (s8 (rfl:W5=W5):(if h:W5=W5 then a (h▸r)•(h▸x) else (0:P.S W5))=_).symm)
           ·
             exact(s9 h).trans ((smul_zero (A:=P.S W6) c).symm.trans<|
              z5 (c • ·)
               (s9 h:(if h:W5=W6 then a (h▸r)•(h▸x) else (0:P.S W6))=0).symm)⟩,
        λe a=>z2 λW6 r=>by
          change (if h:W5=W6 then a ((h▸r).cons e)•(h▸x) else (0:P.S W6))=
            (if h:W5=W6 then a (h▸r.cons e)•(h▸x) else (0:P.S W6))
          by_cases h:W5=W6
          · subst h;rfl
          · rw[s9 h,s9 h]⟩
      have hy:y=∑W5,∑p,(j W5 (y W5 p)).p u (Pi.single p (1:K)):=
       z2 λw r=>by
         let ev:(em P).S u →+ P.S w:=
           mk' (λk=>k w r) λ_ _=>rfl
         refine Eq.trans ?_ ((s6 ev
           (λW5=>∑p,(j W5 (y W5 p)).p u (Pi.single p (1:K))) univ).trans
            (zC λW5 _=>s6 ev (λp=>(j W5 (y W5 p)).p u (Pi.single p (1:K))) univ)).symm
         refine Eq.trans ?_ (aE w
           (λW5=>∑p,ev ((j W5 (y W5 p)).p u (Pi.single p (1:K))))
           λ_ h=>z8 λ_ _=>s9 h).symm
         refine Eq.trans ?_ (aE r (λp=>ev ((j w (y w p)).p u (Pi.single p (1:K))))
           λp h=>(s8 (rfl:w=w)).trans (by
             change (Pi.single (M:=λ_:zR w u=>K) p 1 r)•y w p=0
             rw[os h,zero_smul])).symm
         exact((s8 (rfl:w=w)).trans (by
           change (Pi.single (M:=λ_:zR w u=>K) r 1 r)•y w r=y w r
           rw[r5,one_smul])).symm
      change φ.p u y=0;rw[hy,s6];exact z8 λW5 _=>
       (s6 (φ.p u) (λp=>(j W5 (y W5 p)).p u (Pi.single p (1:K)))
         univ).trans<|z8 λp _=>
         z5 (λk:a6 _ _=>k.p u (Pi.single p (1:K))) ((g6 hU W5).elim (φ.comp (j W5 (y W5 p))) 0)⟩
 have dN:∀{P:aa K V}(hP:ab P),eX P->c8 (gk P)= -dH (c8 P):=
  λhP hp=>by simpa[(eT (aQ hP)).mpr (d5 hP hp)] using ez hP
 have eN:∀x y:V->ℤ,av (-x) y= -av x y/\av x (-y)= -av x y:=λ_ _=>
  ⟨by
   simp only[av,Pi.neg_apply,neg_mul,mul_neg,q6];abel,
   by simp only[av,Pi.neg_apply,mul_neg,q6];abel⟩
 have a0:∀(E:ax K V),(∀n,ab (a5 E n))->
    ∃P U:ℤ->aa K V,(∀n,ab (P n))/\(∀n,eX (P n))/\
      (∀n Z,am Z->Subsingleton (a6 Z (P n)))/\(∀n,ab (U n))/\
      (∀n,am (U n))/\(∀n,zN (aX (a5 E n) (bo (P n) (U n))))/\
      ∀n,zN (aX (a5 (au E) n) (bo (gk (P n)) (aW (U (n-1))))):=λE hE=>by
  choose P U hP hp hs hU hn he using λn=>m8 (hE n)
  refine⟨P,U,hP,hp,hs,hU,hn,he,λn=>?_⟩
  let e0:=((mv (he n).some).trans (nd _ _)).trans<|az (cR _ _) λu=>
    ⟨λ_ _ h=>zP h (((cE (hU n)).mpr (hn n) u).elim ..),λa=>⟨(a,0),rfl⟩⟩
  let e1:=((iy (he (n-1)).some).trans (m5 _ _)).trans<|az (cw _ _) λu=>
    ⟨λ_ _ h=>zP ((d5 (hP _) (hp _) u).elim ..) h,λa=>⟨(0,a),rfl⟩⟩
  exact⟨(bV E n (hE n)).some.trans<|az
    ⟨λu=>(e0.hom.p u).prodMap (e1.hom.p u),λc x=>zP (e0.hom.C c x.1) (e1.hom.C c x.2)⟩
    λu=>(e0.equiv u).bijective.prodMap (e1.equiv u).bijective⟩
 obtain⟨PC,UC,hPC,hpC,_,hUC,hnC,heC,eNC⟩:=a0 C hC
 obtain⟨PD,UD,hPD,hpD,hsD,hUD,hnD,heD,eND⟩:=a0 D hD
 have eu:∀{A B:aa K V}(hA:ab A) (hB:ab B),
    (Subsingleton (b9 A B)->(finrank K (a6 A B):ℤ)=av (c8 A) (c8 B))/\
    (Subsingleton (a6 A B)->(finrank K (b9 A B):ℤ)= -av (c8 A) (c8 B)):=
  λ{A B} hA hB=>by
    have:=dY hA hB;exact
    ⟨λ_=>by
     rw[oj (M:=b9 A B)] at this;omega,
     λ_=>by rw[oj (M:=a6 A B)] at this;omega⟩
 have hN:∀n,(Subsingleton (a6 (a5 (au C) n) (a5 (au D) n))/\
    Subsingleton (b9 (a5 (au C) n) (a5 (au D) (n+1))))↔
    Subsingleton (a6 (PC n) (PD n))/\Subsingleton (b9 (UC (n-1)) (PD n))/\
    Subsingleton (a6 (UC (n-1)) (UD (n-1)))/\Subsingleton (a6 (PC n) (UD n))/\
    Subsingleton (b9 (UC (n-1)) (UD n)):=λn=>by
  have iN (m):ji (gk (PD m)):=kO (hPD m)
  rw[(aT (eNC n).some (eND n).some).toEquiv.subsingleton_congr,(bO (eNC n).some (eND (n+1)).some).toEquiv.subsingleton_congr,iR,i7,ov,@sb _ _ _ (gB (cI (hPC n)) (cI (hPD n))) _ _ _ (gB (hPC n) (hPD n)) (by
      rw[(eu (cI (hPC n)) (cI (hPD n))).1 (c5 (iN n) _),(eu (hPC n) (hPD n)).1 (bA (hpC n) _),dN (hPC n) (hpC n),dN (hPD n) (hpD n),(eN _ _).1,(eN _ _).2,neg_neg,gc]),
    @sb _ _ _ (gB (aQ (hUC _)) (cI (hPD n))) _ _ _ (fp (hUC _) (hPD n)) (by
      rw[(eu (aQ (hUC _)) (cI (hPD n))).1 (c5 (iN n) _),(eu (hUC _) (hPD n)).2 (hsD n _ (hnC _)),fs (hUC _) (hnC _),dN (hPD n) (hpD n),(eN _ _).2,gc]),
    @sb _ _ _ (gB (aQ (hUC _)) (aQ (hUD _))) _ _ _ (gB (hUC _) (hUD _))
      (by exact_mod_cast js (hUC _) (hUD _) (hnC _) (hnD _)),
    @sb _ _ _ (fp (cI (hPC n)) (aQ (hUD n))) _ _ _ (gB (hPC n) (hUD n)) (by
      rw[(eu (cI (hPC n)) (aQ (hUD n))).2 (zNT _ (hUD n)),(eu (hPC n) (hUD n)).1 (bA (hpC n) _),dN (hPC n) (hpC n),fs (hUD n) (hnD n),(eN _ _).1,neg_neg,gc]),
    @sb _ _ _ (fp (aQ (hUC _)) (aQ (hUD n))) _ _ _ (fp (hUC _) (hUD n))
      (by exact_mod_cast fH (hUC _) (hUD n) (hnD n))]
  exact⟨λ⟨⟨a,_,b,c⟩,_,d,_,e⟩=>⟨a,b,c,d,e⟩,λ⟨a,b,c,d,e⟩=>⟨⟨a,zNT _ (hUD _),b,c⟩,c5 (iN _) _,d,c5 (iN _) _,e⟩⟩
 have h0:∀n,(Subsingleton (a6 (a5 C n) (a5 D n))/\
    Subsingleton (b9 (a5 C n) (a5 D (n+1))))↔
    Subsingleton (a6 (PC n) (PD n))/\Subsingleton (a6 (PC n) (UD n))/\
    Subsingleton (a6 (UC n) (UD n))/\Subsingleton (b9 (UC n) (PD (n+1)))/\
    Subsingleton (b9 (UC n) (UD (n+1))):=λn=>by
  rw[(aT (heC n).some (heD n).some).toEquiv.subsingleton_congr,(bO (heC n).some (heD (n+1)).some).toEquiv.subsingleton_congr,iR,i7]
  exact⟨λ⟨⟨a,b,_,c⟩,_,_,d,e⟩=>⟨a,b,c,d,e⟩,λ⟨a,b,c,d,e⟩=>⟨⟨a,b,hsD n _ (hnC n),c⟩,bA (hpC n) _,bA (hpC n) _,d,e⟩⟩
 simp only[fQ,hN,h0]
 exact⟨λh n=>let a:=h n;let b:=ov n 1▸h (n+1)
    ⟨a.1,a.2.2.2.1,b.2.2.1,b.2.1,b.2.2.2.2⟩,
  λh n=>let a:=h n;let b:=ox n 1▸h (n-1)
    ⟨a.1,b.2.2.2.1,b.2.2.1,a.2.1,b.2.2.2.2⟩⟩
def b8 {C D:ax K V} (φ:aq C D):ax K V where
 o n:=bo (D.o n) (C.o (n-1))
 d n:=⟨λu=>⟨⟨λx=>((D.d n).p u x.1+(φ.f (n-1)).p u x.2,-(C.d (n-1)).p u x.2),
  λx y=>zP (by
    change (D.d n).p u (x.1+y.1)+(φ.f (n-1)).p u (x.2+y.2)=
     ((D.d n).p u x.1+(φ.f (n-1)).p u x.2) +
      ((D.d n).p u y.1+(φ.f (n-1)).p u y.2)
    rw[s5,s5];abel)
   (by change -(C.d _).p u (x.2+y.2)= -_ + -_;rw[s5,neg_add])⟩,
  λc x=>zP (by change (D.d n).p u (c•x.1)+(φ.f _).p u (c•x.2)=c•(_+_);simp only[s7,smul_add])
   (by change -(C.d _).p u (c•x.2)=c•-_;rw[s7,smul_neg])⟩,
  λe x=>zP
   ((z6 (· + ·) ((D.d n).C e x.1) ((φ.f (n-1)).C e x.2)).trans
    (s5 ((D.o (n-1)).act e) _ _).symm)
   ((z5 Neg.neg ((C.d (n-1)).C e x.2)).trans
    (r3 ((C.o (n-1-1)).act e) _).symm)⟩
 dd n:=a6.ext<|z1 λu=>nM λx=>zP
  (by
    have hd:(D.d (n-1)).p u ((D.d n).p u x.1)=0:=
     z5 (λk:a6 _ _=>k.p u x.1) (D.dd n)
    have hc:(D.d (n-1)).p u ((φ.f (n-1)).p u x.2)=
      (φ.f (n-1-1)).p u ((C.d (n-1)).p u x.2):=
     z5 (λk:a6 _ _=>k.p u x.2) (φ.C (n-1))
    exact(z6 (· + ·) (((D.d (n-1)).p u).map_add _ _)
     (((φ.f (n-1-1)).p u).map_neg _)).trans
     (by rw[hd,t8,hc,oy]))
  (by change -(C.d _).p u (-_)=0;rw[r3,neg_neg];exact z5 (λk:a6 _ _=>k.p u x.2) (C.dd (n-1)))
lemma cJ {C D:ax K V} (φ:aq C D) (n:ℤ):
  ∃(ι:a6 (a5 D n) (a5 (b8 φ) n))
    (π:a6 (a5 (b8 φ) n) (a5 C (n-1))),
    (∀u,oK ((an φ n).p u) (ι.p u))/\
    (∀u,oK (ι.p u) (π.p u))/\
    (∀u,oK (π.p u) ((an φ (n-1)).p u)):=by
 have e1:=ov n 1;have e2:=ox n 1
 have hcb:∀u e Q2,(aK (b8 φ) n).p u (e,Q2)=
    ((aK D n).p u e+(φ.f n).p u ((a4 (F:=C.o) e1).p u Q2), -(C.d n).p u ((a4 (F:=C.o) e1).p u Q2)):=λu e Q2=>
  (by
    rintro _ rfl _ _;rfl:∀m (h:_=m) a z,
    (a4 (F:=(b8 φ).o) h).p u (a+(φ.f _).p u z,-(C.d _).p u z)=
    ((a4 (F:=D.o) h).p u a+(φ.f m).p u ((a4 (F:=C.o) h).p u z), -(C.d m).p u ((a4 (F:=C.o) h).p u z))) n e1 _ Q2
 refine⟨an ⟨λ_=>dO _ _,λm=>a6.ext<|z1 λu=>nM λ_=>
    zP ((z5 (_ + ·) (t5 ((φ.f (m-1)).p u))).trans (t9 _)) ((z5 Neg.neg (t5 ((C.d (m-1)).p u))).trans neg_zero)⟩ n,
  ⟨λu=>mapQ _ _ ⟨⟨λz=>⟨z.1.2,neg_eq_zero.mp (z5 Prod.snd z.2)⟩,
      λ_ _=>rfl⟩,λ_ _=>rfl⟩ λ_ h=>
      let⟨⟨e,Q2⟩,hy⟩:=nv h
      nw ⟨-(a4 (F:=C.o) e2.symm).p u
       ((a4 (F:=C.o) e1).p u Q2),oq<|by
       have ad: -(C.d n).p u ((a4 (F:=C.o) e1).p u Q2)=_:=
         z5 Prod.snd ((hcb u e Q2).symm.trans (z5 Subtype.val hy))
       change (a4 _).p u ((C.d _).p u (-_))=_
       rw[r3,r3,c6 C e2.symm]
       have hcc:∀{a b c:ℤ}(g:a=b) (k:b=c) (w:(C.o a).S u),
           (a4 (F:=C.o) k).p u ((a4 (F:=C.o) g).p u w)=
           (a4 (F:=C.o) (g.trans k)).p u w:=by rintro _ _ _ rfl rfl _;rfl
       rw[hcc,show(z5 (· - 1) e2.symm).trans (ov (n-1) 1)=rfl from rfl]
       exact ad⟩,
   λ_=>nZ λ_=>rfl⟩,
  λu=>nZ λd=>⟨λh=>by
      obtain⟨⟨e,Q2⟩,hy⟩:=nv ((nW _).mp h)
      have h1:=(hcb u e Q2).symm.trans (z5 Subtype.val hy)
      have aM:(aK D n).p u e +
         (φ.f n).p u ((a4 (F:=C.o) e1).p u Q2)=d.1:=z5 Prod.fst h1
      exact⟨Submodule.Quotient.mk ⟨_,neg_eq_zero.mp (z5 Prod.snd h1)⟩,
       (nX _).mpr<|nw ⟨-e,oq (by
         change (aK D n).p u (-e)=(φ.f n).p u ((a4 (F:=C.o) e1).p u Q2)-d.1
         rw[r3,<-aM];abel)⟩⟩,
    by
        rintro⟨c,hc⟩;rw[<-hc];refine Quotient.inductionOn' c λc=>
        (nW _).mpr<|nw
          ⟨(0,(a4 (F:=C.o) e1.symm).p u c.1),oq<|
            (hcb u 0 _).trans<|zP
              (by rw[t5,t8,b7];rfl)
              (by rw[b7,c.2,neg_zero];rfl)⟩⟩,
  λu=>nZ λ⟨⟨d,c⟩,hz⟩=>⟨λh=>by
      obtain⟨c',b1⟩:=nv ((nW _).mp h)
      let c0:=(a4 (F:=C.o) e2).p u c'
      have a0:(C.d n).p u c0=c:=
       (c6 C e2 u c').trans (z5 Subtype.val b1)
      exact⟨Submodule.Quotient.mk ⟨d+(φ.f n).p u c0,by
         have aL:(D.d n).p u ((φ.f n).p u c0)=(φ.f (n-1)).p u ((C.d n).p u c0):=
           z5 (λk:a6 _ _=>k.p u c0) (φ.C n)
         rw[LinearMap.mem_ker,s5,aL,a0];exact z5 Prod.fst hz⟩,
       (nX _).mpr<|nw
         ⟨(0,(a4 (F:=C.o) e1.symm).p u c0),oq<|
           (hcb u 0 _).trans<|zP
             (by rw[t5,t8,b7];exact(ow d _).symm)
             (by change -((C.d n).p u ((a4 e1).p u ((a4 e1.symm).p u c0)))=0-c;rw[b7,a0,zero_sub])⟩⟩,
    by rintro⟨d',j⟩;rw[<-j];exact Quotient.inductionOn' d' λ_=>rfl⟩,
  λu=>nZ λc=>⟨λh=>by
      obtain⟨d',j⟩:=nv ((nW _).mp h)
      have b0:(D.d n).p u ((a4 (F:=D.o) e2).p u d')=(φ.f (n-1)).p u c.1:=
       (c6 D e2 u d').trans (z5 Subtype.val j)
      exact⟨Submodule.Quotient.mk ⟨(-(a4 (F:=D.o) e2).p u d',c.1),zP
       (by change (D.d n).p u (-_)+_=0;rw[r3,b0,oz])
       (by change -(C.d (n-1)).p u c.1=0;rw[c.2,neg_zero])⟩,rfl⟩,
    by
        rintro⟨z,a3⟩;rw[<-a3];refine Quotient.inductionOn' z λ⟨⟨d,c'⟩,hz⟩=>
        (nW _).mpr<|nw
          ⟨-(a4 (F:=D.o) e2.symm).p u d,oq<|by
            change (a4 _).p u ((D.d _).p u (-_))=(φ.f (n-1)).p u c'
            rw[r3,r3,c6 D e2.symm]
            have hcc:∀{a b c:ℤ}(g:a=b) (k:b=c) (w:(D.o a).S u),
               (a4 (F:=D.o) k).p u ((a4 (F:=D.o) g).p u w)=
               (a4 (F:=D.o) (g.trans k)).p u w:=by rintro _ _ _ rfl rfl _;rfl
            rw[hcc,show(z5 (· - 1) e2.symm).trans (ov (n-1) 1)=rfl from rfl]
            exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left (z5 Prod.fst hz))⟩⟩⟩
def kn [zI V][zA V]
  {C D:ax K V} (φ:aq C D) (n:ℤ):
  aX (a5 (au (b8 φ)) n) (a5 (b8 (dQ φ)) n):=by
 let fw:aq (au (b8 φ)) (b8 (dQ φ)):=
  ⟨λ_=>⟨λ_=>⟨⟨λx=>
     (((λW5 p=>(x.1 W5 p).1),λa p=>(x.2 a p).1),((λW5 p=>(x.1 W5 p).2),λa p=>-(x.2 a p).2)),
    λ⟨_,_⟩ ⟨_,_⟩=>zP rfl (zP rfl (z2 λ_ _=>neg_add ..))⟩,
    λc ⟨_,_⟩=>zP rfl (zP rfl (z2 λ_ _=>(smul_neg c _).symm))⟩,λ_ _=>rfl⟩,
   λm=>a6.ext<|z1 λu=>nM λ⟨x1,x2⟩=>zP
    (zP (z2 λW5 p=>
       (add_right_comm ((D.d m).p W5 (x1 W5 p).1)
        ((aC (D.o (m-1))).p u (λa q=>(x2 a q).1) W5 p)
        ((φ.f (m-1)).p W5 (x1 W5 p).2)).trans
       (z5 (((D.d m).p W5 (x1 W5 p).1+(φ.f (m-1)).p W5 (x1 W5 p).2) + ·) (bx (cR (D.o (m-1)) (C.o (m-1-1))) u x2 W5 p).symm))
     (z2 λa p=>
       (z5 (-(D.d (m-1)).p a.2.1 (x2 a p).1 + ·) (((φ.f (m-1-1)).p a.2.1).map_neg (x2 a p).2)).trans
        (neg_add ((D.d (m-1)).p a.2.1 (x2 a p).1) ((φ.f (m-1-1)).p a.2.1 (x2 a p).2)).symm))
    (zP (z2 λW5 p=>by
       have h1:=bx (cw (D.o (m-1)) (C.o (m-1-1))) u x2 W5 p
       let g2:(cH (C.o (m-1-1))).S u:=λa q=>(x2 a q).2
       have h2:(aC (C.o (m-1-1))).p u (-g2) W5 p=
         -(aC (C.o (m-1-1))).p u g2 W5 p:=
        z9 (z9 (r3 ((aC (C.o (m-1-1))).p u) g2) W5) p
       exact(z5 (λz=>-((C.d (m-1)).p W5 (x1 W5 p).2+z)) h2).trans ((neg_add ((C.d (m-1)).p W5 (x1 W5 p).2) _).trans (z5 (-(C.d (m-1)).p W5 (x1 W5 p).2 + ·) ((neg_neg _).trans h1.symm))))
     (z2 λa p=>z5 (λz=>- -z) (((C.d (m-1-1)).p a.2.1).map_neg (x2 a p).2)))⟩
 let bw (m:ℤ) (u:V) (y:((b8 (dQ φ)).o m).S u):
    ((au (b8 φ)).o m).S u:=
  (λW5 p=>(y.1.1 W5 p,y.2.1 W5 p),λa p=>(y.1.2 a p,-y.2.2 a p))
 have hl (m u x):bw m u ((fw.f m).p u x)=x:=
  zP rfl (z2 λ_ _=>zP rfl (neg_neg _))
 have hr (m u y):(fw.f m).p u (bw m u y)=y:=
  zP rfl (zP rfl (z2 λ_ _=>neg_neg _))
 exact cy fw ⟨λm=>⟨λu=>⟨⟨bw m u,
    λ⟨_,_⟩ ⟨_,_⟩=>zP rfl (z2 λ_ _=>zP rfl (neg_add ..))⟩,
    λc ⟨_,_⟩=>zP rfl (z2 λ_ _=>zP rfl (smul_neg c _).symm)⟩,λ_ _=>rfl⟩,
  λm=>a6.ext<|z1 λu=>nM λy=>by
    have hc:((b8 (dQ φ)).d m).p u ((fw.f m).p u (bw m u y))=
       (fw.f (m-1)).p u (((au (b8 φ)).d m).p u (bw m u y)):=
     z5 (λk:a6 _ _=>k.p u (bw m u y)) (fw.C m)
    rw[hr m u y] at hc
    exact(hl (m-1) u _).symm.trans (z5 (bw (m-1) u) hc.symm)⟩ hl hr n
end
def v8(K V:Type)[Field K][Fintype V][DecidableEq V][Quiver.{1} V](M:ModuleCat.{1} (w3 K V)ᵐᵒᵖ):Prop:=Nontrivial (zX M (oQ K V) (w4 K V M))/\∀i:ℕ,i≠w4 K V M->Subsingleton (zX M (oQ K V) i)
def y3(n:ℕ)(i:Fin n):Fin n:=⟨n-1-i.1,by omega⟩
def y4(n:ℕ)(i:Fin n):Fin n:=if h:1<n then if i.1=0 then ⟨1,h⟩ else if i.1=1 then ⟨0,by omega⟩ else i else i
def y5:Fin 6->Fin 6 | ⟨0,_⟩=>5 | ⟨1,_⟩=>1 | ⟨2,_⟩=>4 | ⟨3,_⟩=>3 | ⟨4,_⟩=>2 | ⟨5,_⟩=>0
def zQ(V:Type)[Quiver.{1} V]{W:Type}(adj:W->W->Prop)(ω:W->W):Prop:=∃e:V≃W,(∀u v:V,Subsingleton (u⟶v))/\(∀u v:V,zN (u⟶v)->¬zN (v⟶u))/\(∀u v:V,(zN (u⟶v)\/zN (v⟶u))↔adj (e u) (e v))/\(∀u v:V,zN (u⟶v)↔zN (e.symm (ω (e u))⟶e.symm (ω (e v))))
def zW(V:Type)[Quiver.{1} V]:Prop:=(∃r,zQ V (dynkinAdjA (2*r+1)) (y3 (2*r+1)))\/(∃r,2<=r/\v9 V (dynkinAdjD (2*r)))\/(∃r,2<=r/\zQ V (dynkinAdjD (2*r+1)) (y4 (2*r+1)))\/zQ V (dynkinAdjE 6) y5\/v9 V (dynkinAdjE 7)\/v9 V (dynkinAdjE 8)
section
def aV{n:ℕ}(adj:Fin n->Fin n->Prop)[w8 adj]:ℕ->Fin n->Fin n->ℤ
 | 0,v,u=>if u=v then 1 else 0
 | 1,v,u=>if adj u v then 1 else 0
 | t+2,v,u=>(∑w,if adj u w then aV adj (t+1) v w else 0)-aV adj t v u
lemma mQ{n:ℕ}{a:Fin n->Fin n->Prop}[w8 a](f:Fin n->ℤ)(u:Fin n)(s:Finset (Fin n))(h:∀w,a u w↔w∈s):(∑w,if a u w then f w else 0)=∑w∈s,f w:=by
 simp_rw [h];exact(Finset.sum_filter ..).symm.trans (z5 (Finset.sum · f)
  (Finset.ext λw=>by simp))
lemma jY{n:ℕ}{adj:Fin n->Fin n->Prop}[w8 adj]{h:ℕ}(hh:2<=h){opp:Fin n->Fin n}(c:∀v u,aV adj (h-2) v u=if u=opp v then 1 else 0)(e:∀v u,aV adj (h-1) v u=0)(t:ℕ)(ht:t<=h-2)(v u:Fin n):aV adj (h-2-t) v u=aV adj t (opp v) u:=by
 induction t using v5 generalizing u with
 | h t ih=>match t with
  | 0=>exact c v u
  | 1=>
   have h0:=e v u;rw[(by omega:h-1=h-3+2),aV,(by omega:h-3+1=h-2)] at h0
   simp_rw [c] at h0
   rw[aE (opp v) (λw=>if adj u w then if w=opp v then (1:ℤ) else 0 else 0)
    λw hw=>by rw[t6 hw,ite_self],t7 rfl] at h0
   rw[(by omega:h-2-1=h-3)];change _=if adj u _ then (1:ℤ) else 0;linarith
  | t+2=>
   have h0:=ih t (by omega) (by omega) u
   rw[(by omega:h-2-t=h-2-(t+2)+2),aV,(by omega:h-2-(t+2)+1=h-2-(t+1))] at h0
   simp_rw [ih (t+1) (by omega) (by omega)] at h0;dsimp[aV];linarith
lemma lq{n:ℕ}{adj:Fin n->Fin n->Prop}[w8 adj]{h:ℕ}(hh:2<=h){opp:Fin n->Fin n}(hsym:∀t ≤ h-2,∀v u,aV adj (h-2-t) v u=aV adj t (opp v) u)(hvan:∀v u,aV adj (h-1) v u=0)(s:ℕ)(hs:s<=h-2)(v u:Fin n):aV adj (h+s) v u= -aV adj s (opp v) u:=by
 induction s using v5 generalizing u with
 | h s ih=>match s with
  | 0=>
   rw[Nat.add_zero,(by omega:h=h-2+2)]
   conv_lhs=>unfold aV
   simp[hvan,(by omega:h-2+1=h-1),<-hsym 0 (by omega) v u]
  | 1=>
   rw[(by omega:h+1=h-1+2)];conv_lhs=>unfold aV
   rw[(by omega:h-1+1=h+0),hvan,sub_zero]
   simp_rw [ih 0 (by omega) (by omega),aV]
   rw[aE (opp v) (λw=>if adj u w then -(if w=opp v then (1:ℤ) else 0) else 0)
    λw hw=>by rw[t6 hw,neg_zero,ite_self],t7 rfl]
   split_ifs <;> rfl
  | s+2=>
   rw[(by omega:h+(s+2)=h+s+2)];conv_lhs=>unfold aV
   rw[(by omega:h+s+1=h+(s+1)),ih s (by omega) (by omega)]
   have hn:(∑w,if adj u w then aV adj (h+(s+1)) v w else 0)=
     -∑w,if adj u w then aV adj (s+1) (opp v) w else 0:=by
    rw[<-oa];refine zC λw _=>?_
    rw[ih (s+1) (by omega) (by omega)];split_ifs <;> rfl
   rw[hn];dsimp[aV];ring
structure aU (n:ℕ) where
 adj:Fin n->Fin n->Prop
 decAdj:w8 adj
 h:ℕ
 opp:Fin n->Fin n
 root:Fin n
 dist:Fin n->Fin n->ℕ
 symm:∀i j,adj i j->adj j i
 dist_zero:∀i j,dist i j=0↔i=j
 dist_symm:∀i j,dist i j=dist j i
 dist_adj:∀k i j,adj i j->dist k j=dist k i+1\/dist k i=dist k j+1
 dist_step:∀i j,i≠j->∃w,adj i w/\dist w j+1=dist i j
 dist_uniq:∀i j w1 w2,adj i w1->adj i w2->dist w1 j<dist i j->dist w2 j<dist i j->
  w1=w2
 dist_le_h:∀i j,dist i j<=h-2
 dist_le_n:∀i j,dist i j<=n-1
 Y:2<=h
 h_ge3:1<n->3<=h
 I:∀i,opp (opp i)=i
 O:∀i j,adj i j->adj (opp i) (opp j)
 opp_par:∀i,((h:ℤ)-2+dist root i-dist root (opp i)) % 2=0
 F:1<n->h % 4=0->∃i,opp i≠i
 T:∀x:Fin n->ℤ,x≠0->
  0<2*∑i,x i ^ 2-∑i,∑j,@ite _ (adj i j) (decAdj i j) (x i*x j) 0
 cheb_nonneg:∀t<h-1,∀v u,0<=@aV n adj decAdj t v u
 cheb_top:∀v u,@aV n adj decAdj (h-2) v u=if u=opp v then 1 else 0
 cheb_van:∀v u,@aV n adj decAdj (h-1) v u=0
lemma aU.opp_parity {n:ℕ} (D:aU n) (d:Fin n->ℤ)
  (hd:∀i j,D.adj i j->d j=d i+1\/d i=d j+1) (i:Fin n):
  ((D.h:ℤ)-2+d i-d (D.opp i)) % 2=0:=by
 have hp (k):∀j,D.dist D.root j=k->(d j-d D.root-k) % 2=0:=by
  induction k with
  | zero=>intro j h;simp[(D.dist_zero ..).mp h]
  | succ k ih=>
   intro j e;obtain⟨w,ha,hw⟩:=D.dist_step j D.root λh=>by
    simp[h,(D.dist_zero ..).mpr] at e
   have c:D.dist D.root w=k:=by rw[D.dist_symm w,D.dist_symm j] at hw;omega
   have h1:=ih w c;rw[Nat.cast_succ];rcases hd j w ha with h2 | h2 <;> omega
 have:=hp _ i rfl;have:=hp _ (D.opp i) rfl;have:=D.opp_par i;omega
def iJ(b k:ℕ):ℕ:=if k=0 then 2 else if k=1 then 2+b else k
def bS(b i j:ℕ):ℕ:=if i=j then 0 else (if iJ b i ≤ iJ b j then iJ b j-iJ b i else iJ b i-iJ b j)+(if i<2 then 1 else 0)+(if j<2 then 1 else 0)
def l6(b i j:ℕ):Prop:=(i=0/\j=2)\/(i=2/\j=0)\/(i=1/\j=2+b)\/(i=2+b/\j=1)\/(2<=i/\i+1=j)\/(2<=j/\j+1=i)
lemma u4{b n:ℕ}(hb:b≤1)(k i j:Fin n)(h:l6 b i.1 j.1):bS b k.1 j.1=bS b k.1 i.1+1∨bS b k.1 i.1=bS b k.1 j.1+1:=by
 have rg(x:ℕ):(x=0∧iJ b x=2)∨(x=1∧iJ b x=2+b)∨(2≤x∧iJ b x=x):=by dsimp only[iJ];split_ifs <;> omega
 have:=rg k.1;have:=rg i.1;have:=rg j.1;rcases h with h|h|h|h|h|h <;> (dsimp only[bS];split_ifs <;> omega)
lemma u5{b n:ℕ}(hb:b≤1)(hn:4≤n)(i j:Fin n)(h:i≠j):∃w:Fin n,l6 b i.1 w.1∧bS b w.1 j.1+1=bS b i.1 j.1:=by
 have rg(x:ℕ):(x=0∧iJ b x=2)∨(x=1∧iJ b x=2+b)∨(2≤x∧iJ b x=x):=by dsimp only[iJ];split_ifs <;> omega
 have:=v6 h;have:=rg i.1;have:=rg j.1
 by_cases hi:i.1<2;· exact⟨⟨iJ b i.1,by omega⟩,by have:=rg (iJ b i.1);dsimp only[bS,l6];split_ifs <;> omega⟩
 by_cases hj:j.1<2∧i.1=iJ b j.1;· exact⟨j,by dsimp only[l6];omega,by dsimp only[bS];split_ifs <;> omega⟩
 exact if g:(iJ b j.1) < i.1 then ⟨⟨i.1-1,by omega⟩,by dsimp only[l6];omega,by have:=rg (i.1-1);dsimp only[bS];split_ifs <;> omega⟩ else ⟨⟨i.1+1,by omega⟩,by dsimp only[l6];omega,by have:=rg (i.1+1);dsimp only[bS];split_ifs <;> omega⟩
lemma jy{b n:ℕ}(hb:b<=1)(hn:4<=n):(∀i j:Fin n,bS b i.1 j.1=0↔i=j)/\ (∀i j:Fin n,bS b i.1 j.1=bS b j.1 i.1)/\ (∀k i j:Fin n,l6 b i.1 j.1->bS b k.1 j.1=bS b k.1 i.1+1\/bS b k.1 i.1=bS b k.1 j.1+1)/\ (∀i j:Fin n,i≠j->∃w:Fin n,l6 b i.1 w.1/\ bS b w.1 j.1+1=bS b i.1 j.1)/\ (∀i j w1 w2:Fin n,l6 b i.1 w1.1->l6 b i.1 w2.1->bS b w1.1 j.1<bS b i.1 j.1->bS b w2.1 j.1<bS b i.1 j.1->w1=w2)/\ (∀i j:Fin n,bS b i.1 j.1<=n-1):=
 have rg(k:ℕ):(k=0∧iJ b k=2)∨(k=1∧iJ b k=2+b)∨(2≤k∧iJ b k=k):=by dsimp only[iJ];split_ifs <;> omega
 ⟨λi j=>⟨λg=>ot (by have:=rg i.1;have:=rg j.1;dsimp only[bS] at g;split_ifs at g <;> omega),λg=>by simp[g,bS]⟩,λi j=>by have:=rg i.1;have:=rg j.1;dsimp only[bS];split_ifs <;> omega,u4 hb,u5 hb hn,λi j w1 w2 h1 h2 g1 g2=>ot (by have:=rg i.1;have:=rg j.1;have:=rg w1.1;have:=rg w2.1;dsimp only[l6] at h1 h2;rcases lt_or_ge i.1 2 with hi|hi <;> [omega;(dsimp only[bS] at g1 g2;rw[if_neg (by omega:¬i.1<2)] at g1 g2;split_ifs at g1 g2 <;> omega)]),λi j=>by have:=rg i.1;have:=rg j.1;dsimp only[bS];split_ifs <;> omega⟩
instance instDecAdjA (n:ℕ):w8 (dynkinAdjA n):=
 λ_ _=>by unfold dynkinAdjA;infer_instance
def ng(n t:ℕ)(v u:Fin n):ℤ:=
 if (t+v.1+u.1) % 2=0/\v.1<=u.1+t/\u.1<=v.1+t/\t<=v.1+u.1/\
  t+v.1+u.1<=2*n-2 then 1 else 0
lemma lZ {n:ℕ} (hn:1<=n) (t:ℕ) (ht:t<=n) (v u:Fin n):
  aV (dynkinAdjA n) t v u=ng n t v u:=by
 induction t using v5 generalizing u with
 | h t ih=>match t with
  | 0=>simp only[aV,ng,y6];split_ifs <;> omega
  | 1=>simp only[aV,ng,dynkinAdjA];split_ifs <;> omega
  | t+2=>
   rw[aV,ih t (by omega) (by omega)]
   have i1:=ih (t+1) (by omega) (by omega)
   have hs:(∑w,if dynkinAdjA n u w then aV (dynkinAdjA n) (t+1) v w else 0)=
     (if h:0<u.1 then ng n (t+1) v ⟨u.1-1,by omega⟩ else 0) +
     (if h:u.1+1<n then ng n (t+1) v ⟨u.1+1,h⟩ else 0):=by
    by_cases h1:0<u.1 <;> by_cases h2:u.1+1<n <;> simp only[h1,h2,↓reduceDIte]
    · rw[mQ _ u {⟨u.1-1,by omega⟩,⟨u.1+1,h2⟩} λ_=>by
       simp[dynkinAdjA,y6];omega,oZ (Fin.ne_of_val_ne (by dsimp;omega)),i1,i1]
    · rw[t9,mQ _ u {⟨u.1-1,by omega⟩} λ_=>by
      simp[dynkinAdjA,y6];omega,oY,i1]
    · rw[t8,mQ _ u {⟨u.1+1,h2⟩} λ_=>by
      simp[dynkinAdjA,y6];omega,oY,i1]
    · exact z8 λ_ _=>if_neg (by dsimp[dynkinAdjA];omega)
   rw[hs];dsimp[ng];split_ifs <;> omega
lemma jk {n:ℕ} (a:Fin n->Fin n->Prop) (d:w8 a)
  (x:Fin n->ℤ) (s:Finset (Fin n×Fin n))
  (hs:∀i j,a i j↔(i,j)∈s\/(j,i)∈s) (hd:∀p∈s,(p.2,p.1)∉s):
  ∑i,∑j,@ite _ (a i j) (d i j) (x i*x j) 0=2*∑p∈s,x p.1*x p.2:=by
 have h1 (p:Fin n×Fin n):@ite _ (a p.1 p.2) (d p.1 p.2) (x p.1*x p.2) 0=
   (if p∈s then x p.1*x p.2 else 0)+if (p.2,p.1)∈s then x p.1*x p.2 else 0:=by
  by_cases g1:p∈s;· simp[g1,hd p g1,(hs ..).mpr (.inl g1)]
  · by_cases g2:(p.2,p.1)∈s <;> simp[g1,g2,hs]
 rw[<-Finset.sum_product'];simp_rw [h1]
 rw[o1,two_mul]
 have hf (q:Fin n×Fin n->Prop) [DecidablePred q]:
   (∑p∈univ ×ˢ univ,if q p then x p.1*x p.2 else 0)=
    ∑p∈Finset.univ.filter q,x p.1*x p.2:=
  (Finset.sum_filter ..).symm.trans (z5 (Finset.sum · _) (Finset.ext λ_=>by simp))
 rw[hf,hf,show Finset.univ.filter (·∈s)=s from Finset.ext λ_=>by simp]
 exact z5 (_ + ·) (Finset.sum_bij (λ(p:Fin n×Fin n) _=>p.swap) (by simp)
  (λ_ _ _ _=>Prod.swap_inj.mp) (λp m=>⟨p.swap,by simpa using m,rfl⟩)
  λ_ _=>mul_comm ..)
lemma mj{m:ℕ}(y:Fin (m+1)->ℤ):2*∑i,y i ^ 2-2*∑i:Fin m,y i.castSucc*y i.succ=y 0 ^ 2+y (.last m) ^ 2+∑i:Fin m,(y i.castSucc-y i.succ) ^ 2:=by
 induction m with
 | zero=>simp[Fin.last];ring
 | succ m ih=>
   have h:=ih (y ∘ Fin.castSucc);simp only[Fin.sum_univ_castSucc,v7,Fin.castSucc_zero] at h ⊢;dsimp[Fin.last,Fin.succ,Fin.castSucc] at h ⊢;linarith
lemma l0{m:ℕ}{y:Fin (m+1)->ℤ}(hs:∑i:Fin m,(y i.castSucc-y i.succ) ^ 2=0)(hm:y (.last m)=0)(i):y i=0:=by
 have st (j:Fin m):y j.castSucc=y j.succ:=nJ<|sq_eq_zero_iff.mp<|(Finset.sum_eq_zero_iff_of_nonneg λ_ _=>sq_nonneg _).mp hs j (mem_univ j)
 rcases i with ⟨i,hi⟩;induction h:m-i generalizing i with
 | zero=>exact(z5 y (ot (by dsimp[Fin.last];omega))).trans hm
 | succ _ ih=>exact(st ⟨i,by omega⟩).trans (ih (i+1) (by omega) (by omega))
lemma mr {n:ℕ} (hn:1<=n) (dec:w8 (dynkinAdjA n))
  (x:Fin n->ℤ) (hx:x≠0):
  0<2*∑i,x i ^ 2-∑i,∑j,@ite _ (dynkinAdjA n i j) (dec i j) (x i*x j) 0:=by
 let e:Fin (n-1+1)≃Fin n:=finCongr (by omega)
 rw[<-o3 e (x · ^ 2),jk _ dec x
   (Finset.univ.image λi:Fin (n-1)=>(e i.castSucc,e i.succ))
   (λi j=>by
    simp only[dynkinAdjA,Finset.mem_image,mem_univ,true_and,Prod.ext_iff,o2,e,finCongr_apply,Fin.val_cast,Fin.val_castSucc,Fin.val_succ]
    exact⟨λh=>h.imp (λk=>⟨⟨i.1,by omega⟩,rfl,k⟩)
     λk=>⟨⟨j.1,by omega⟩,rfl,k⟩,by rintro(⟨_,_⟩ | ⟨_,_⟩) <;> omega⟩)
   (by simp[Prod.ext_iff,y6,e];omega),Finset.sum_image λ_ _ _ _ h=>ot (by simpa[Prod.ext_iff,y6,e] using h)]
 have c:=mj (x ∘ e);simp only[v7] at c;rw[c]
 by_contra hle
 have g1:=sq_nonneg (x (e 0));have g2:=sq_nonneg (x (e (.last (n-1))))
 have g3:0<=∑i:Fin (n-1),(x (e i.castSucc)-x (e i.succ)) ^ 2:=
  Finset.sum_nonneg λi _=>sq_nonneg _
 have z3:∑i:Fin (n-1),((x ∘ e) i.castSucc-(x ∘ e) i.succ) ^ 2=0:=by simp only[v7];linarith
 have z2:(x ∘ e) (.last (n-1))=0:=sq_eq_zero_iff.mp (by dsimp;linarith)
 exact hx<|z1 λi=>by simpa[e] using l0 z3 z2 (e.symm i)
def kc (n:ℕ) (hn:1<=n):aU n:=
 ⟨dynkinAdjA n,instDecAdjA n,n+1,y3 n,⟨0,hn⟩,λi j=>max i.1 j.1-min i.1 j.1,λ_ _=>Or.symm,λ_ _=>by simp only[y6];omega,λ_ _=>by omega,λ_ _ _ h=>by unfold dynkinAdjA at h;omega,λi j h=>have:=v6 h;if g:i.1<j.1 then
   ⟨⟨i.1+1,by omega⟩,.inl rfl,by dsimp;omega⟩
   else ⟨⟨i.1-1,by omega⟩,.inr (by dsimp;omega),by dsimp;omega⟩,λ_ _ _ _ h1 h2 _ _=>ot (by unfold dynkinAdjA at h1 h2;omega),λ_ _=>by omega,λ_ _=>by omega,by omega,λ_=>by omega,λ_=>ot (by dsimp[y3];omega),λ_ _ h=>by simp only[dynkinAdjA,y3] at h ⊢;omega,λ_=>by dsimp[y3];omega,λ_ _=>⟨⟨0,hn⟩,by simp[y3,y6];omega⟩,mr hn _,λt _ _ _=>by rw[lZ hn t (by omega)];unfold ng;split_ifs <;> omega,λ_ _=>by rw[lZ hn _ (by omega)];simp only[ng,y3,y6];split_ifs <;> omega,λ_ _=>by change aV _ n _ _=0;rw[lZ hn n le_rfl];unfold ng;split_ifs <;> omega⟩
instance instDecAdjD (n:ℕ):w8 (dynkinAdjD n):=
 λ_ _=>by unfold dynkinAdjD;infer_instance
def mn (n t v u:ℕ):ℤ:=
 let a:=min v u;let b:=max v u
 if 2*n-4<t then 0
 else if b<2 then if t % 2≠0 then 0 else if (a=b/\t % 4=0)\/(a≠b/\t % 4≠0) then 1 else 0
 else if a<2 then if (b-1+t) % 2=0/\b-1<=t/\t+b<=2*n-3 then 1 else 0
 else if (a+b+t) % 2≠0 then 0
 else (if b<=t+a/\t+a+b<=2*n-2 then 1 else 0) +
  (if a+b<=t+2/\t+b<=2*n-4+a then 1 else 0)
lemma u6{n t v u:ℕ}(hn:4≤n)(ht:t+2≤2*n-3)(hu:u<2)(hv:¬v<2):mn n (t+1) v 2-mn n t v u=mn n (t+2) v u:=by
 have c1(s):mn n s v u=if 2*n-4<s then 0 else if (v-1+s)%2=0∧v-1≤s∧s+v≤2*n-3 then 1 else 0:=by simp only[mn,(by omega:min v u=u),(by omega:max v u=v),hu,hv,↓reduceIte]
 rw[c1,c1];dsimp only[mn];rw[(by omega:min v 2=2),(by omega:max v 2=v),if_neg hv,if_neg (by omega:¬(2:ℕ)<2),if_neg (by omega:¬2*n-4<t+1),if_neg (by omega:¬2*n-4<t)]
 by_cases g:(2+v+(t+1))%2=0 <;> [rw[t6 (not_not.mpr g)];rw[t7 g]] <;> split_ifs <;> omega
lemma u7{n t v:ℕ}(hn:4≤n)(ht:t+2≤2*n-3)(hv:v<2):mn n (t+1) v 0+(mn n (t+1) v 1+mn n (t+1) v 3)-mn n t v 2=mn n (t+2) v 2:=by
 have c0(a)(ha:a<2):mn n (t+1) v a=if (t+1)%2=0 then if (v=a∧(t+1)%4=0)∨(v≠a∧(t+1)%4≠0) then 1 else 0 else 0:=by
  dsimp only[mn];rw[if_neg (by omega),if_pos (by omega:max v a<2)];by_cases g:(t+1)%2=0 <;> [rw[if_neg (not_not.mpr g),if_pos g];rw[if_pos g,if_neg g]];simp only[(by omega:min v a=max v a↔v=a),(by omega:min v a≠max v a↔v≠a)]
 have c1(s w)(hw:2≤w):mn n s v w=if 2*n-4<s then 0 else if (w-1+s)%2=0∧w-1≤s∧s+w≤2*n-3 then 1 else 0:=by
  dsimp only[mn];rw[if_neg (by omega:¬max v w<2),if_pos (by omega:min v w<2),(by omega:max v w=w)]
 rw[c0 0 (by omega),c0 1 (by omega),c1 _ 3 (by omega),c1 _ 2 (by omega),c1 _ 2 (by omega),t6 (by omega:¬2*n-4<t+1),t6 (by omega:¬2*n-4<t)]
 by_cases g:(t+1)%2=0 <;> simp only[g,↓reduceIte] <;> split_ifs <;> omega
lemma w9{n s v w:ℕ}(hv:¬v<2)(hw:2≤w):mn n s v w=(if ¬2*n-4<s∧(v+w+s)%2=0∧v≤s+w∧w≤s+v∧s+v+w≤2*n-2 then 1 else 0)+if ¬2*n-4<s∧(v+w+s)%2=0∧v+w≤s+2∧s+v≤2*n-4+w∧s+w≤2*n-4+v then 1 else 0:=by
 dsimp only[mn];rw[if_neg (by omega:¬max v w<2),if_neg (by omega:¬min v w<2)];rcases le_total v w with g|g <;> simp only[min_eq_left g,max_eq_right g,min_eq_right g,max_eq_left g] <;> split_ifs <;> omega
lemma u8{n t v:ℕ}(hn:4≤n)(ht:t+2≤2*n-3)(hv:¬v<2):mn n (t+1) v 0+(mn n (t+1) v 1+mn n (t+1) v 3)-mn n t v 2=mn n (t+2) v 2:=by
 have c(a)(ha:a<2):mn n (t+1) v a=if (v+t)%2=0∧v≤t+2∧t+v≤2*n-4 then 1 else 0:=by dsimp only[mn];rw[if_neg (by omega),if_neg (by omega:¬max v a<2),if_pos (by omega:min v a<2),(by omega:max v a=v)];split_ifs <;> omega
 rw[c 0 (by omega),c 1 (by omega),w9 hv (by omega:2≤3),w9 hv le_rfl,w9 hv le_rfl]
 by_cases p:(v+t)%2=0
 · simp only[p,(by omega:(v+3+(t+1))%2=0),(by omega:(v+2+t)%2=0),(by omega:(v+2+(t+2))%2=0),true_and]
   let q1(s w):=if ¬2*n-4<s∧v≤s+w∧w≤s+v∧s+v+w≤2*n-2 then (1:ℤ) else 0
   let q2(s w):=if ¬2*n-4<s∧v+w≤s+2∧s+v≤2*n-4+w∧s+w≤2*n-4+v then (1:ℤ) else 0
   let r:=if v≤t+2∧t+v≤2*n-4 then (1:ℤ) else 0
   have e1:r+q1 (t+1) 3-q1 t 2=q1 (t+2) 2:=by dsimp only[r,q1];split_ifs <;> omega
   have e2:r+q2 (t+1) 3-q2 t 2=q2 (t+2) 2:=by dsimp only[r,q2];split_ifs <;> omega
   change r+(r+(q1 (t+1) 3+q2 (t+1) 3))-(q1 t 2+q2 t 2)=q1 (t+2) 2+q2 (t+2) 2;omega
 · simp only[(by omega:(v+t)%2=1),(by omega:(v+3+(t+1))%2=1),(by omega:(v+2+t)%2=1),(by omega:(v+2+(t+2))%2=1),Nat.one_ne_zero,false_and,and_false,↓reduceIte];rfl
lemma u9{n t v u:ℕ}(hn:4≤n)(ht:t+2≤2*n-3)(hu:2<u)(c:u+1<n):mn n (t+1) v (u-1)+mn n (t+1) v (u+1)-mn n t v u=mn n (t+2) v u:=by
 by_cases hv:v<2
 · have k(s w)(hw:2≤w):mn n s v w=if 2*n-4<s then 0 else if (w-1+s)%2=0∧w-1≤s∧s+w≤2*n-3 then 1 else 0:=by dsimp only[mn];rw[if_neg (by omega:¬max v w<2),if_pos (by omega:min v w<2),(by omega:max v w=w)]
   rw[k _ _ (by omega),k _ _ (by omega),k _ _ (by omega),k _ _ (by omega)];split_ifs <;> omega
 · rw[w9 hv (by omega),w9 hv (by omega),w9 hv (by omega),w9 hv (by omega)]
   by_cases p:(v+u+t)%2=0
   · simp only[(by omega:(v+(u-1)+(t+1))%2=0),(by omega:(v+(u+1)+(t+1))%2=0),p,(by omega:(v+u+(t+2))%2=0),true_and]
     let q1(s w):=if ¬2*n-4<s∧v≤s+w∧w≤s+v∧s+v+w≤2*n-2 then (1:ℤ) else 0
     let q2(s w):=if ¬2*n-4<s∧v+w≤s+2∧s+v≤2*n-4+w∧s+w≤2*n-4+v then (1:ℤ) else 0
     have e1:q1 (t+1) (u-1)+q1 (t+1) (u+1)-q1 t u=q1 (t+2) u:=by dsimp only[q1];split_ifs <;> omega
     have e2:q2 (t+1) (u-1)+q2 (t+1) (u+1)-q2 t u=q2 (t+2) u:=by dsimp only[q2];split_ifs <;> omega
     change q1 (t+1) (u-1)+q2 (t+1) (u-1)+(q1 (t+1) (u+1)+q2 (t+1) (u+1))-(q1 t u+q2 t u)=q1 (t+2) u+q2 (t+2) u;omega
   · simp only[(by omega:(v+(u-1)+(t+1))%2=1),(by omega:(v+(u+1)+(t+1))%2=1),(by omega:(v+u+t)%2=1),(by omega:(v+u+(t+2))%2=1),Nat.one_ne_zero,false_and,and_false,↓reduceIte];rfl
lemma j1{n t v u:ℕ}(hn:4<=n)(ht:t+2<=2*n-3)(hu:u<2)(hv:v<2):mn n (t+1) v 2-mn n t v u=mn n (t+2) v u:=by
 have m1(s):mn n s v 2=if 2*n-4<s then 0 else if (1+s)%2=0/\1<=s/\s+2<=2*n-3 then 1 else 0:=by dsimp only[mn];rw[if_neg (by omega:¬max v 2<2),if_pos (by omega:min v 2<2),(by omega:max v 2=2)]
 have m2(s):mn n s v u=if 2*n-4<s then 0 else if s%2≠0 then 0 else if (v=u/\s%4=0)\/(v≠u/\s%4≠0) then 1 else 0:=by dsimp only[mn];rw[if_pos (by omega:max v u<2)];simp only[(by omega:min v u=max v u↔v=u),(by omega:min v u≠max v u↔v≠u)]
 rw[m1,m2,m2];by_cases g1:2*n-4<t+2;· split_ifs <;> omega
 rw[if_neg (by omega:¬2*n-4<t+1),if_neg (by omega:¬2*n-4<t)];by_cases g:v=u <;> [simp only[g,ne_eq,not_true_eq_false,true_and,false_and,or_false];simp only[g,ne_eq,not_false_eq_true,true_and,false_and,false_or]] <;> split_ifs <;> omega
lemma j2{n t v:ℕ}(hn:4<=n)(ht:t+2<=2*n-3)(hv:v<n):mn n (t+1) v (n-2)-mn n t v (n-1)=mn n (t+2) v (n-1):=by
 by_cases g:v<2
 · have k(s w)(hw:2<=w):mn n s v w=if 2*n-4<s then 0 else if (w-1+s)%2=0/\w-1<=s/\s+w<=2*n-3 then 1 else 0:=by dsimp only[mn];rw[if_neg (by omega:¬max v w<2),if_pos (by omega:min v w<2),(by omega:max v w=w)]
   rw[k _ _ (by omega),k _ _ (by omega),k _ _ (by omega)];split_ifs <;> omega
 · rw[w9 g (by omega),w9 g (by omega),w9 g (by omega)]
   by_cases p:(v+n+t)%2=1
   · simp only[(by omega:(v+(n-2)+(t+1))%2=0),(by omega:(v+(n-1)+t)%2=0),(by omega:(v+(n-1)+(t+2))%2=0),true_and]
     let q1(s w):=if ¬2*n-4<s/\v<=s+w/\w<=s+v/\s+v+w<=2*n-2 then (1:ℤ) else 0
     let q2(s w):=if ¬2*n-4<s/\v+w<=s+2/\s+v<=2*n-4+w/\s+w<=2*n-4+v then (1:ℤ) else 0
     have e1:q1 (t+1) (n-2)-q1 t (n-1)=q1 (t+2) (n-1):=by dsimp only[q1];split_ifs <;> omega
     have e2:q2 (t+1) (n-2)-q2 t (n-1)=q2 (t+2) (n-1):=by dsimp only[q2];split_ifs <;> omega
     change q1 (t+1) (n-2)+q2 (t+1) (n-2)-(q1 t (n-1)+q2 t (n-1))=q1 (t+2) (n-1)+q2 (t+2) (n-1);omega
   · simp only[(by omega:(v+(n-2)+(t+1))%2=1),(by omega:(v+(n-1)+t)%2=1),(by omega:(v+(n-1)+(t+2))%2=1),Nat.one_ne_zero,false_and,and_false,↓reduceIte];rfl
lemma lY{n:ℕ}(hn:4<=n)(t:ℕ)(ht:t<=2*n-3)(v u:Fin n):aV (dynkinAdjD n) t v u=mn n t v.1 u.1:=by
 induction t using v5 generalizing u with
 | h t ih=>
  rcases t with _ | _ | t
  · by_cases h:u=v;· subst h;rw[aV,if_pos rfl];dsimp only[mn];rw[if_neg (by omega),min_self,max_self];split_ifs <;> omega
    · have:=v6 h;rw[aV,if_neg h];dsimp only[mn];rcases le_total v.1 u.1 with g|g <;> [simp only[min_eq_left g,max_eq_right g];simp only[min_eq_right g,max_eq_left g]] <;> split_ifs <;> omega
  · by_cases h:dynkinAdjD n u v <;> [rw[aV,if_pos h];rw[aV,if_neg h]]
    all_goals dsimp only[dynkinAdjD] at h;dsimp only[mn];rcases le_total v.1 u.1 with g|g <;> [simp only[min_eq_left g,max_eq_right g];simp only[min_eq_right g,max_eq_left g]] <;> split_ifs <;> omega
  · rw[aV,ih t (by omega) (by omega)];have i1:=ih (t+1) (by omega) (by omega)
    have s1(k)(hk:k<n)(h:∀w:Fin n,dynkinAdjD n u w↔w.1=k):(∑w,if dynkinAdjD n u w then aV (dynkinAdjD n) (t+1) v w else 0)=mn n (t+1) v.1 k:=by rw[mQ _ u {⟨k,hk⟩} λw=>by simp[y6,h],oY,i1]
    by_cases hu2:u.1<2;· rw[s1 2 (by omega) λ_=>by dsimp[dynkinAdjD];omega];by_cases hv:v.1<2 <;> [exact j1 hn ht hu2 hv;exact u6 hn ht hu2 hv]
    by_cases he2:u.1=2
    · let q0:Fin n:=⟨0,by omega⟩;let q1:Fin n:=⟨1,by omega⟩;let q3:Fin n:=⟨3,by omega⟩
      have hq(w:Fin n):dynkinAdjD n u w↔w∈({q0,q1,q3}:Finset (Fin n)):=by rw[v4,v4,Finset.mem_singleton,y6,y6,y6];unfold dynkinAdjD;change _↔w.1=0\/w.1=1\/w.1=3;omega
      rw[mQ _ u _ hq,p2 (by simp[y6,q0,q1,q3]),oZ (by simp[y6,q1,q3]),i1,i1,i1,he2];dsimp only[q0,q1,q3];by_cases hv:v.1<2 <;> [exact u7 hn ht hv;exact u8 hn ht hv]
    by_cases c:u.1+1<n
    · rw[mQ _ u {⟨u.1-1,by omega⟩,⟨u.1+1,c⟩} λ_=>by simp only[v4,Finset.mem_singleton,dynkinAdjD,y6];omega,oZ (Fin.ne_of_val_ne (by dsimp;omega)),i1,i1];exact u9 hn ht (by omega) c
    · rw[s1 (n-2) (by omega) λ_=>by dsimp[dynkinAdjD];omega,(by omega:u.1=n-1)];exact j2 hn ht v.2
lemma mq {n:ℕ} (hn:4<=n) (dec:w8 (dynkinAdjD n))
  (x:Fin n->ℤ) (hx:x≠0):
  0<2*∑i,x i ^ 2-∑i,∑j,@ite _ (dynkinAdjD n i j) (dec i j) (x i*x j) 0:=by
 let y (i:Fin (n-3+1)):=x ⟨i.1+2,by omega⟩
 let a0:Fin n:=⟨0,by omega⟩;let a1:Fin n:=⟨1,by omega⟩;let a2:Fin n:=⟨2,by omega⟩
 let st:=Finset.univ.image λi:Fin (n-3)=>((⟨i.1+2,by omega⟩:Fin n),(⟨i.1+3,by omega⟩:Fin n))
 let eq:Fin 2⊕Fin (n-3+1)≃Fin n:=
  ⟨Sum.elim (λi=>⟨i.1,by omega⟩) λi=>⟨i.1+2,by omega⟩,λi=>if h:i.1<2 then .inl ⟨i.1,h⟩ else .inr ⟨i.1-2,by omega⟩,by
     rintro(⟨i,hi⟩ | ⟨i,hi⟩)
     · simp only[Sum.elim_inl,hi,↓reduceDIte]
     ·
      have hn2:¬i+2<2:=by omega
      simp only[Sum.elim_inr,hn2,↓reduceDIte,Sum.inr.injEq,y6];omega,λ⟨i,hi⟩=>by dsimp;by_cases g:i<2 <;> simp[g,y6];omega⟩
 have h1:(∑i,x i ^ 2)=x a0 ^ 2+x a1 ^ 2+∑i,y i ^ 2:=by rw[<-o3 eq (x · ^ 2),o5,Fin.sum_univ_two];rfl
 have h2:(∑i,∑j,@ite _ (dynkinAdjD n i j) (dec i j) (x i*x j) 0)=
    2*(x a0*y 0+x a1*y 0+∑i:Fin (n-3),y i.castSucc*y i.succ):=by
  rw[jk _ dec x (insert (a0,a2) (insert (a1,a2) st))
    (λi j=>by
        have:=i.2;have:=j.2;simp only[dynkinAdjD,v4,st,Finset.mem_image,mem_univ,true_and,Prod.ext_iff,o2,a0,a1,a2]
        exact⟨by
         rintro(h|h|h|h|h|h) <;> [exact .inl (.inl h);
         exact .inr (.inl h.symm);exact .inl (.inr (.inl h));
         exact .inr (.inr (.inl h.symm));
         exact .inl (.inr (.inr ⟨⟨i.1-2,by omega⟩,by dsimp;omega⟩));
         exact .inr (.inr (.inr ⟨⟨j.1-2,by omega⟩,by dsimp;omega⟩))],by rintro((h|h|⟨_,h⟩)|(h|h|⟨_,h⟩)) <;> omega⟩)
    (by
       simp only[v4,st,Finset.mem_image,mem_univ,true_and,Prod.ext_iff,o2,a0,a1,a2];rintro _ (h|h|⟨_,_⟩) (g|g|⟨_,_⟩) <;> omega),p2 (by simp[a0,a1,a2,st,y6]),p2 (by simp[a1,a2,st,y6]),Finset.sum_image λ_ _ _ _ h=>ot (by simpa[Prod.ext_iff,y6] using h)]
  dsimp only[y,a0,a1,a2,Fin.val_zero,Fin.val_castSucc,Fin.val_succ,zero_add];ring
 have:=mj y
 have:2*(2*∑i,x i ^ 2-∑i,∑j,@ite _ (dynkinAdjD n i j) (dec i j) (x i*x j) 0)=
    (2*x a0-y 0) ^ 2+(2*x a1-y 0) ^ 2+2*y (.last _) ^ 2 +
    2*∑i:Fin (n-3),(y i.castSucc-y i.succ) ^ 2:=by rw[h1,h2];linarith
 by_contra hle;refine hx<|z1 λ⟨i,hi⟩=>?_
 have:=sq_nonneg (2*x a0-y 0);have:=sq_nonneg (2*x a1-y 0)
 have:=sq_nonneg (y (.last _))
 have:=Finset.sum_nonneg (s:=univ) λ(j:Fin (n-3)) _=>sq_nonneg (y j.castSucc-y j.succ)
 have hy:=l0 (y:=y) (by linarith) (sq_eq_zero_iff.mp (by linarith));have:=hy 0
 rcases i with _ | _ | i
 · have:2*x a0-y 0=0:=sq_eq_zero_iff.mp (by linarith);change x a0=0;linarith
 · have:2*x a1-y 0=0:=sq_eq_zero_iff.mp (by linarith);change x a1=0;linarith
 · exact hy ⟨i,by omega⟩
def kb (n:ℕ) (hn:4<=n):aU n:=
 let opp:Fin n->Fin n:=if n % 2=1 then y4 n else id
 let dp:=jy (b:=0) (n:=n) (by omega) hn
 ⟨dynkinAdjD n,instDecAdjD n,2*n-2,opp,⟨2,by omega⟩,λi j=>bS 0 i.1 j.1,λ_ _ h=>by unfold dynkinAdjD at h ⊢;omega,dp.1,dp.2.1,dp.2.2.1,dp.2.2.2.1,dp.2.2.2.2.1,λi j=>(dp.2.2.2.2.2 i j).trans (by omega),dp.2.2.2.2.2,by omega,λ_=>by omega,λi=>ot (by by_cases ho:n%2=1 <;> [simp only[opp,ho,↓reduceIte,y4];simp[opp,ho]];split_ifs <;> simp_all),λi j h=>by by_cases ho:n%2=1 <;> [simp only[opp,ho,↓reduceIte,y4,dynkinAdjD] at h ⊢;simpa[opp,ho] using h];split_ifs at h ⊢ <;> simp_all,λi=>(by
   have e2:1<n:=by omega
   by_cases ho:n%2=1
   · simp only[opp,ho,↓reduceIte,↓reduceDIte,y4,e2]
     by_cases g0:i.1=0;· rw[if_pos g0,g0];dsimp only;have:bS 0 2 0=1∧bS 0 2 1=1:=⟨rfl,rfl⟩;omega
     by_cases g1:i.1=1;· rw[if_neg g0,if_pos g1,g1];dsimp only;have:bS 0 2 0=1∧bS 0 2 1=1:=⟨rfl,rfl⟩;omega
     rw[t6 g0,t6 g1];omega
   · simp only[opp,ho,↓reduceIte,id_eq];omega),
  λ_ _=>⟨⟨0,by omega⟩,Fin.ne_of_val_ne (by change((if n%2=1 then y4 n else id) ⟨0,by omega⟩).1≠0;rw[if_pos (by omega:n%2=1)];dsimp only[y4];rw[dif_pos (by omega:1<n),if_pos rfl];exact Nat.one_ne_zero)⟩,
  mq hn _,λt _ v u=>by rw[lY hn t (by omega) v u];dsimp only[mn];split_ifs <;> omega,λv u=>(by
   have h1:1<n:=by omega
   rw[lY hn _ (by omega) v u];dsimp only[mn];rw[if_neg (by omega)]
   by_cases hv:v.1<2
   · by_cases hu:u.1<2
     · rw[t7 (by omega:max v.1 u.1<2)];have em:min v.1 u.1=max v.1 u.1↔v.1=u.1:=by omega
       simp only[em,ne_eq];by_cases ho:n%2=1 <;> simp only[opp,ho,↓reduceIte,y4,h1,id_eq,y6] <;> split_ifs <;> simp_all <;> omega
     · rw[t6 (by omega:¬max v.1 u.1<2),t7 (by omega:min v.1 u.1<2),(by omega:max v.1 u.1=u.1)];by_cases ho:n%2=1 <;> simp only[opp,ho,↓reduceIte,y4,h1,id_eq,y6] <;> split_ifs <;> simp_all <;> omega
   · by_cases hu:u.1<2
     · rw[t6 (by omega:¬max v.1 u.1<2),t7 (by omega:min v.1 u.1<2),(by omega:max v.1 u.1=v.1)];by_cases ho:n%2=1 <;> simp only[opp,ho,↓reduceIte,y4,h1,id_eq,y6] <;> split_ifs <;> simp_all <;> omega
     · rw[t6 (by omega:¬max v.1 u.1<2),t6 (by omega:¬min v.1 u.1<2)]
       have:(min v.1 u.1=v.1∧max v.1 u.1=u.1)∨(min v.1 u.1=u.1∧max v.1 u.1=v.1):=by rw[min_def,max_def];split_ifs <;> omega
       have oeq:(opp v).1=v.1:=by by_cases ho:n%2=1 <;> simp only[opp,ho,↓reduceIte,y4,h1,id_eq];split_ifs <;> omega
       simp only[y6,oeq];split_ifs <;> omega),λv u=>by rw[lY hn _ (by omega) v u];dsimp[mn];split_ifs <;> omega⟩
abbrev V8:=ℤ×ℤ×ℤ×ℤ×ℤ×ℤ×ℤ×ℤ
def ls(a:V8):Fin 8->ℤ
 | 0=>a.1 | 1=>a.2.1 | 2=>a.2.2.1 | 3=>a.2.2.2.1
 | 4=>a.2.2.2.2.1 | 5=>a.2.2.2.2.2.1 | 6=>a.2.2.2.2.2.2.1 | 7=>a.2.2.2.2.2.2.2
def mX(a:V8):Prop:=0<=a.1/\0<=a.2.1/\0<=a.2.2.1/\0<=a.2.2.2.1/\0<=a.2.2.2.2.1/\0<=a.2.2.2.2.2.1/\0<=a.2.2.2.2.2.2.1/\0<=a.2.2.2.2.2.2.2
def jF(n:ℕ)(b:V8):V8:=
 (b.2.2.1,b.2.2.2.1,b.1+b.2.2.2.1,b.2.1+b.2.2.1+b.2.2.2.2.1,b.2.2.2.1+b.2.2.2.2.2.1,b.2.2.2.2.1+if 7<=n then b.2.2.2.2.2.2.1 else 0,(if 7<=n then b.2.2.2.2.2.1 else 0)+if 8<=n then b.2.2.2.2.2.2.2 else 0,if 8<=n then b.2.2.2.2.2.2.1 else 0)
def j6 (n:ℕ) (a b:V8):V8:=let c:=jF n b
 (c.1-a.1,c.2.1-a.2.1,c.2.2.1-a.2.2.1,c.2.2.2.1-a.2.2.2.1,c.2.2.2.2.1-a.2.2.2.2.1,c.2.2.2.2.2.1-a.2.2.2.2.2.1,c.2.2.2.2.2.2.1-a.2.2.2.2.2.2.1,c.2.2.2.2.2.2.2-a.2.2.2.2.2.2.2)
def mV:Fin 8->V8
 | 0=>(1,0,0,0,0,0,0,0) | 1=>(0,1,0,0,0,0,0,0) | 2=>(0,0,1,0,0,0,0,0) | 3=>(0,0,0,1,0,0,0,0)
 | 4=>(0,0,0,0,1,0,0,0) | 5=>(0,0,0,0,0,1,0,0) | 6=>(0,0,0,0,0,0,1,0) | 7=>(0,0,0,0,0,0,0,1)
def fC(n:ℕ)(a b:V8):ℕ->V8×V8
 | 0=>(a,b) | t+1=>fC n b (j6 n a b) t
def mS(n:ℕ):ℕ->V8->V8->V8->Prop
 | 0,a,b,w=>a=w/\b=(0,0,0,0,0,0,0,0) | k+1,a,b,w=>mX a/\mS n k b (j6 n a b) w
lemma jO{n k:ℕ}{a b w:V8}(h:mS n k a b w)(t:ℕ):(t<k->mX (fC n a b t).1)/\ (t=k->(fC n a b t).1=w/\(fC n a b t).2=(0,0,0,0,0,0,0,0)):=by
 induction k generalizing a b t with
 | zero=>exact⟨λg=>(Nat.not_lt_zero _ g).elim,(·▸h)⟩
 | succ k ih=>cases t with
  | zero=>exact⟨λ_=>h.1,by simp⟩
  | succ t=>
   exact⟨λg=>(ih h.2 t).1 (Nat.lt_of_succ_lt_succ g),λg=>(ih h.2 t).2 (Nat.succ.inj g)⟩
lemma jd {n:ℕ} (hn:n=6\/n=7\/n=8)
  (c:w8 (dynkinAdjE n)) (t:ℕ) (v u:Fin n):
  @aV n (dynkinAdjE n) c t v u=
   ls (fC n (mV ⟨v.1,by omega⟩) (jF n (mV ⟨v.1,by omega⟩)) t).1 ⟨u.1,by omega⟩/\
  @aV n (dynkinAdjE n) c (t+1) v u=
   ls (fC n (mV ⟨v.1,by omega⟩) (jF n (mV ⟨v.1,by omega⟩)) t).2 ⟨u.1,by omega⟩:=by
 have e (a b:V8) (s:ℕ):fC n a b (s+1)=
   ((fC n a b s).2,j6 n (fC n a b s).1 (fC n a b s).2):=by
  induction s generalizing a b with | zero=>rfl | succ s ih=>exact ih _ _
 induction t generalizing u with
 | zero=>dsimp[aV,fC];rcases hn with rfl | rfl | rfl <;> fin_cases v <;> fin_cases u <;>
    simp[mV,jF,ls,dynkinAdjE]
 | succ t ih=>
  rw[e];refine⟨(ih u).2,?_⟩;dsimp[aV,j6]
  simp_rw [λw=>(ih w).2,(ih u).1]
  rcases hn with rfl | rfl | rfl <;>
   simp only[Fin.sum_univ_six,Fin.sum_univ_seven,Fin.sum_univ_eight] <;>
   fin_cases u <;> simp[ls,jF,dynkinAdjE]
lemma mo {n:ℕ} (hn:n=6\/n=7\/n=8)
  (dec:w8 (dynkinAdjE n)) (x:Fin n->ℤ) (hx:x≠0):
  0<2*∑i,x i ^ 2-∑i,∑j,@ite _ (dynkinAdjE n i j) (dec i j) (x i*x j) 0:=by
 let y (i:Fin 8):ℤ:=if h:i.1<n then x ⟨i.1,h⟩ else 0
 have:60*(2*∑i,x i ^ 2-∑i,∑j,@ite _ (dynkinAdjE n i j) (dec i j) (x i*x j) 0)=
   30*(2*y 0-y 2) ^ 2+30*(2*y 1-y 3) ^ 2+10*(3*y 2-2*y 3) ^ 2 +
   2*(5*y 3-6*y 4) ^ 2+3*(4*y 4-5*y 5) ^ 2+5*(3*y 5-4*y 6) ^ 2 +
   10*(2*y 6-3*y 7) ^ 2+30*y 7 ^ 2:=by
  rcases hn with rfl|rfl|rfl <;> (simp only[Fin.sum_univ_six,Fin.sum_univ_seven,Fin.sum_univ_eight,dynkinAdjE,y];dsimp;norm_num;ring)
 by_contra hle
 have z {a:ℤ} (h:a ^ 2<=0):a=0:=sq_eq_zero_iff.mp (h.antisymm (sq_nonneg a))
 have:=sq_nonneg (2*y 0-y 2);have:=sq_nonneg (2*y 1-y 3);have:=sq_nonneg (3*y 2-2*y 3)
 have:=sq_nonneg (5*y 3-6*y 4);have:=sq_nonneg (4*y 4-5*y 5);have:=sq_nonneg (3*y 5-4*y 6)
 have:=sq_nonneg (2*y 6-3*y 7);have:=sq_nonneg (y 7)
 have:=z (a:=y 7) (by omega);have:=z (a:=2*y 6-3*y 7) (by omega)
 have:=z (a:=3*y 5-4*y 6) (by omega);have:=z (a:=4*y 4-5*y 5) (by omega)
 have:=z (a:=5*y 3-6*y 4) (by omega);have:=z (a:=3*y 2-2*y 3) (by omega)
 have:=z (a:=2*y 1-y 3) (by omega);have:=z (a:=2*y 0-y 2) (by omega)
 refine hx (z1 λi=>?_)
 have:y ⟨i.1,by omega⟩=0:=by rcases hn with rfl | rfl | rfl <;> fin_cases i <;> dsimp at * <;> omega
 simpa[y,i.2] using this
def d9 (n h:ℕ) (hn:n=6\/n=7\/n=8) (hh:n<h)
   (opp:Fin n->Fin n) (a0:∀i,opp (opp i)=i)
   (a3:∀i j,dynkinAdjE n i j->dynkinAdjE n (opp i) (opp j))
   (w:∀i:Fin n,((h:ℤ)-2+bS 1 2 i.1-bS 1 2 (opp i).1) % 2=0)
   (h4:h % 4=0->∃i,opp i≠i)
   (hok:∀v:Fin n,mS n (h-2) (mV ⟨v.1,by omega⟩)
     (jF n (mV ⟨v.1,by omega⟩)) (mV ⟨(opp v).1,by omega⟩)):aU n:=
 let k:w8 (dynkinAdjE n):=λ_ _=>by unfold dynkinAdjE;infer_instance
 let dp:=jy (b:=1) (n:=n) le_rfl (by omega)
 have top (v u):@aV n _ k (h-2) v u=if u=opp v then 1 else 0:=by
   rw[(jd hn k _ v u).1,((jO (hok v) _).2 rfl).1]
   have h1:∀{m:ℕ}(hm:m=6\/m=7\/m=8) (a b:Fin m),ls (mV ⟨b.1,by omega⟩) ⟨a.1,by omega⟩=if a=b then 1 else 0:=by
     rintro _ (rfl | rfl | rfl) a b <;> fin_cases a <;> fin_cases b <;> simp[mV,ls]
   exact h1 hn u (opp v)
 ⟨dynkinAdjE n,k,h,opp,⟨2,by omega⟩,λi j=>bS 1 i.1 j.1,λ_ _ g=>by unfold dynkinAdjE at g ⊢;omega,dp.1,dp.2.1,dp.2.2.1,dp.2.2.2.1,dp.2.2.2.2.1,λi j=>(dp.2.2.2.2.2 i j).trans (by omega),dp.2.2.2.2.2,by omega,λ_=>by omega,a0,a3,w,λ_=>h4,mo hn k,λt ht v u=>if g:t<h-2 then by
      rw[(jd hn k t v u).1]
      rcases(jO (hok v) t).1 g with ⟨a,b,c,d,e,f,p,q⟩
      generalize (⟨u.1,_⟩:Fin 8)=j;fin_cases j <;> assumption
    else by rw[(by omega:t=h-2),top];split_ifs <;> omega,top,λv u=>by rw[(by omega:h-1=h-2+1),(jd hn k _ v u).2,((jO (hok v) _).2 rfl).2];generalize (⟨u.1,_⟩:Fin 8)=j;fin_cases j <;> rfl⟩
def jx:aU 6:=
 d9 6 12 (.inl rfl) (by omega) y5 (λi=>by fin_cases i <;> rfl)
  (λi j=>by fin_cases i <;> fin_cases j <;> simp[dynkinAdjE,y5])
  (λi=>by fin_cases i <;> simp[bS,iJ,y5])
  (λ_=>⟨0,by simp[y5]⟩)
  λv=>by fin_cases v <;> simp[mS,mV,jF,j6,mX,y5]
def jw:aU 7:=
 d9 7 18 (.inr (.inl rfl)) (by omega) id (λ_=>rfl) (λ_ _ h=>h)
  (λ_=>by dsimp;omega) (by omega) λv=>by fin_cases v <;> simp[mS,mV,jF,j6,mX]
def jv:aU 8:=
 d9 8 30 (.inr (.inr rfl)) (by omega) id (λ_=>rfl) (λ_ _ h=>h)
  (λ_=>by dsimp;omega) (by omega) λv=>by fin_cases v <;> simp[mS,mV,jF,j6,mX]
lemma f8{V:Type}[Quiver.{1} V]{n}{a1 a2:Fin n->Fin n->Prop}(h1:ph V a1)(h2:ph V a2)(hs:∀ σ:Fin n≃Fin n,¬∀i j,a1 i j↔a2 (σ i) (σ j)):False:=
 let⟨e1,_,_,g1⟩:=h1;let⟨e2,_,_,g2⟩:=h2
 hs (e1.symm.trans e2) λi j=>by have k1:=g1 (e1.symm i) (e1.symm j);have k2:=g2 (e1.symm i) (e1.symm j);simp only[e1.apply_symm_apply] at k1;exact k1.symm.trans k2
lemma kX {n}{a:Fin n->Fin n->Prop} (i j e c:Fin n)
  (w:j≠e) (n2:j≠c) (k:e≠c) (a1:a i j) (a2:a i e) (a3:a i c)
  (σ:Fin n≃Fin n) (h:∀x y,a x y↔dynkinAdjA n (σ x) (σ y)):False:=by
 have b1:=(h i j).mp a1;have b2:=(h i e).mp a2;have b3:=(h i c).mp a3
 have:=v6 (σ.injective.ne w);have:=v6 (σ.injective.ne n2)
 have:=v6 (σ.injective.ne k);unfold dynkinAdjA at b1 b2 b3;omega
lemma ju{V:Type}[zI V][Quiver.{1} V](hD:pj V):∃(n:ℕ)(_:1<=n) (D:aU n),ph V D.adj/\D.h=w6 V/\card V=n/\ (D.h=n+1->D.adj=dynkinAdjA n)/\ (Even D.h->∀e:V≃Fin n,(∀u v:V,Subsingleton (u⟶v))->(∀u v:V,zN (u⟶v)->¬zN (v⟶u))->(∀u v,(zN (u⟶v)\/zN (v⟶u))↔D.adj (e u) (e v))->(∀u v:V,zN (u⟶v)↔zN (e.symm (D.opp (e u))⟶e.symm (D.opp (e v))))->zW V):=by
 classical
 have hc {m}{a:Fin m->Fin m->Prop}:ph V a->card V=m:=
  λ⟨e,_⟩=>(oh e).trans (og m)
 have eC {m} (hm:m=6\/m=7\/m=8) (ho:ph V (dynkinAdjE m)):
    ¬ph V (dynkinAdjA m)/\¬ph V (dynkinAdjD m):=
  ⟨λhA=>f8 ho hA (kX ⟨3,by omega⟩ ⟨1,by omega⟩ ⟨2,by omega⟩
    ⟨4,by omega⟩ (by simp[y6]) (by simp[y6]) (by simp[y6])
    (by simp[dynkinAdjE]) (by simp[dynkinAdjE]) (by simp[dynkinAdjE])),λhD=>f8 hD ho λσ h=>by
    have c0:=(h ⟨2,by omega⟩ ⟨0,by omega⟩).mp (by simp[dynkinAdjD])
    have c1:=(h ⟨2,by omega⟩ ⟨1,by omega⟩).mp (by simp[dynkinAdjD])
    have c3:=(h ⟨2,by omega⟩ ⟨3,by omega⟩).mp (by simp[dynkinAdjD])
    have l4{a}(g:a<4):a<m:=by rcases hm with rfl|rfl|rfl <;> exact Nat.lt_trans g (by omega)
    have ne(a b)(ha:a<4)(hb:b<4)(g:a≠b):(σ ⟨a,l4 ha⟩).1≠(σ ⟨b,l4 hb⟩).1:=v6 (σ.injective.ne (Fin.ne_of_val_ne g))
    have:=ne 0 1 (by omega) (by omega) (by omega);have:=ne 0 3 (by omega) (by omega) (by omega);have:=ne 1 3 (by omega) (by omega) (by omega)
    have h2:(σ ⟨2,l4 (Nat.lt_succ_of_le (Nat.le_succ 2))⟩).1=3:=by have:=(σ ⟨0,l4 (by omega)⟩).2;have:=(σ ⟨1,l4 (by omega)⟩).2;have:=(σ ⟨2,l4 (by omega)⟩).2;have:=(σ ⟨3,l4 (by omega)⟩).2;unfold dynkinAdjE at c0 c1 c3;rcases hm with rfl|rfl|rfl <;> omega
    have h01(k)(hk:k<2):(σ ⟨k,l4 (Nat.lt_trans hk (Nat.lt_succ_of_le (Nat.le_succ 2)))⟩).1=1:=by
     have hmk:m=6∨m=7∨m=8:=hm;let fk:Fin m:=⟨k,l4 (Nat.lt_trans hk (Nat.lt_succ_of_le (Nat.le_succ 2)))⟩;let f2:Fin m:=⟨2,l4 (Nat.lt_succ_of_le (Nat.le_succ 2))⟩
     have ek:fk.1=k:=rfl;have e2:f2.1=2:=rfl;have h2':(σ f2).1=3:=h2
     have a:=(h f2 fk).mp (by unfold dynkinAdjD;omega);unfold dynkinAdjE at a
     have leaf(r)(hr:r=0∨r=5)(g:(σ fk).1=if r=0 then 2 else 4):False:=by
      let fr:Fin m:=⟨r,by rcases hmk with rfl|rfl|rfl <;> omega⟩;have er:fr.1=r:=rfl;obtain⟨w,hw⟩:=σ.surjective fr
      have b:=(h fk w).mpr (by rw[hw];unfold dynkinAdjE;split_ifs at g <;> omega)
      have ew:w=f2:=ot (by unfold dynkinAdjD at b;omega);have:=z5 Fin.val (ew▸hw);change(σ f2).1=r at this;omega
     by_cases g2:(σ fk).1=2;· exact(leaf 0 (.inl rfl) g2).elim
     by_cases g4:(σ fk).1=4;· exact(leaf 5 (.inr rfl) g4).elim
     rcases a with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,g⟩|⟨_,_⟩|⟨_,_⟩ <;> [omega;omega;omega;exact g;omega;omega]
    exact ne 0 1 (by omega) (by omega) (by omega) ((h01 0 (by omega)).trans (h01 1 (by omega)).symm)⟩
 rcases hD with ⟨n,hn,ho⟩ | ⟨n,hn,ho⟩ | ho | ho | ho
 ·
  obtain rfl:=hc ho;have ex:∃m,1≤m∧ph V (dynkinAdjA m):=⟨_,hn,ho⟩;refine⟨_,hn,kc _ hn,ho,by simp only[dynkinCoxeterNumber,s8 ex,←hc (Nat.find_spec ex).2];rfl,rfl,λ_=>rfl,?_⟩
  rintro⟨k,hk⟩;have he:card V=2*(k-1)+1:=by dsimp[kc] at hk;omega
  generalize card V=m at *;subst he;exact λe s a j i=> .inl ⟨k-1,e,s,a,j,i⟩
 ·
  obtain rfl:=hc ho
  have hnA:¬ph V (dynkinAdjA _):=λhA=>f8 ho hA
    (kX ⟨2,by omega⟩ ⟨0,by omega⟩ ⟨1,by omega⟩ ⟨3,by omega⟩ (by simp[y6])
     (by simp[y6]) (by simp[y6]) (by simp[dynkinAdjD])
     (by simp[dynkinAdjD]) (by simp[dynkinAdjD]))
  have eA:¬∃m,1≤m∧ph V (dynkinAdjA m):=λ⟨_,_,g⟩=>hnA (hc g▸g);have eD:∃m,4≤m∧ph V (dynkinAdjD m):=⟨_,hn,ho⟩
  refine⟨_,by omega,kb _ hn,ho,by simp only[dynkinCoxeterNumber,dif_neg eA,dif_pos eD,←hc (Nat.find_spec eD).2];rfl,rfl,λg=>by dsimp[kb] at g;omega,λ_=>?_⟩
  generalize card V=m at hn ho ⊢;set r:=m / 2;have hr:2≤r:=by omega
  by_cases hp:m % 2=0
  · obtain hm:m=2*r:=by omega
    clear_value r;subst hm;exact λ_ _ _ _ _=> .inr (.inl ⟨r,hr,ho⟩)
  · obtain hm:m=2*r+1:=by omega
    clear_value r;subst hm;intro e s a j i;refine Or.inr (Or.inr (Or.inl ⟨r,hr,e,s,a,j,λu v=>?_⟩));have t:=i u v;have eo:(kb (2*r+1) hn).opp=y4 (2*r+1):=t7 (by omega);rwa[eo] at t
 ·
  have c:=hc ho;obtain⟨nA,nD⟩:=eC (.inl rfl) ho
  have eA:¬∃m,1≤m∧ph V (dynkinAdjA m):=λ⟨_,_,g⟩=>nA (c▸hc g▸g);have eD:¬∃m,4≤m∧ph V (dynkinAdjD m):=λ⟨_,_,g⟩=>nD (c▸hc g▸g);exact⟨6,by omega,jx,ho,by simp only[dynkinCoxeterNumber,s9 eA,s9 eD,t7 ho];rfl,c,by simp[jx,d9],λ_ e s a j i=> .inr (.inr (.inr (.inl ⟨e,s,a,j,i⟩)))⟩
 ·
  have c:=hc ho;obtain⟨nA,nD⟩:=eC (.inr (.inl rfl)) ho
  have eA:¬∃m,1≤m∧ph V (dynkinAdjA m):=λ⟨_,_,g⟩=>nA (c▸hc g▸g);have eD:¬∃m,4≤m∧ph V (dynkinAdjD m):=λ⟨_,_,g⟩=>nD (c▸hc g▸g);have e6:¬ph V (dynkinAdjE 6):=λg=>by have:=hc g;omega
  exact⟨7,by omega,jw,ho,by simp only[dynkinCoxeterNumber,s9 eA,s9 eD,t6 e6,t7 ho];rfl,c,by simp[jw,d9],λ_ _ _ _ _ _=> .inr (.inr (.inr (.inr (.inl ho))))⟩
 ·
  have c:=hc ho;obtain⟨nA,nD⟩:=eC (.inr (.inr rfl)) ho
  have eA:¬∃m,1≤m∧ph V (dynkinAdjA m):=λ⟨_,_,g⟩=>nA (c▸hc g▸g);have eD:¬∃m,4≤m∧ph V (dynkinAdjD m):=λ⟨_,_,g⟩=>nD (c▸hc g▸g);have e6:¬ph V (dynkinAdjE 6):=λg=>by have:=hc g;omega
  have e7:¬ph V (dynkinAdjE 7):=λg=>by have:=hc g;omega
  exact⟨8,by omega,jv,ho,by simp only[dynkinCoxeterNumber,s9 eA,s9 eD,t6 e6,t6 e7,t7 ho];rfl,c,by simp[jv,d9],λ_ _ _ _ _ _=> .inr (.inr (.inr (.inr (.inr ho))))⟩
lemma co{V:Type}[zI V][Quiver.{1} V](hD:pj V):∃(n:ℕ)(_:1<=n) (D:aU n),ph V D.adj/\D.h=w6 V/\card V=n:=
 let⟨n,hn,D,c,e,hc,_,_⟩:=ju hD;⟨n,hn,D,c,e,hc⟩
lemma m1 {V:Type}[Quiver.{1} V]{n:ℕ} (D:aU n) (e:V≃Fin n)
  (a3:∀u v:V,zN (u⟶v)->¬zN (v⟶u))
  (hadj:∀u v:V,(zN (u⟶v)\/zN (v⟶u))↔D.adj (e u) (e v))
  {G:Type*}[CommGroup G] (c:∀{u w:V},(u⟶w)->G)
  (hc:∀{u w:V}(a b:u⟶w),c a=c b):
  ∃g:V->G,∀{u w:V}(a:u⟶w),g w=g u*c a:=by
 classical
 let par (i):=if h:i=D.root then D.root else (D.dist_step i D.root h).choose
 have hp0 (i) (h:i≠D.root):D.adj i (par i)/\D.dist D.root (par i)+1=D.dist D.root i:=by simpa only[par,s9 h,D.dist_symm _ D.root] using (D.dist_step i D.root h).choose_spec
 let st (i):G:=if h:zN (e.symm (par i)⟶e.symm i) then c h.some
  else if h:zN (e.symm i⟶e.symm (par i)) then (c h.some)⁻¹ else 1
 let f:ℕ->Fin n->G:=Nat.rec 1 λ_ r i=>if i=D.root then 1 else r (par i)*st i
 have a0 (k):∀i,D.dist D.root i=k->∀m ≥ k,f m i=if i=D.root then 1 else f k (par i)*st i:=by
  induction k with
  | zero=>
   intro i hi m _;rw[((D.dist_zero ..).mp hi).symm,t7 rfl]
   cases m with | zero=>rfl | succ m=>exact t7 rfl
  | succ k ih=>
   intro i hi m hm;rcases m with _ | m;· omega
   ·
    have hr:i≠D.root:=λh=>by simp[h,(D.dist_zero ..).mpr] at hi
    have d:=(hp0 i hr).2
    change (if i=D.root then 1 else f m (par i)*st i)=
     if i=D.root then 1 else f (k+1) (par i)*st i
    rw[t6 hr,t6 hr,ih _ (by omega) m (by omega),ih _ (by omega) (k+1) (by omega)]
 have b0 (i) (hr:i≠D.root):f n i=f n (par i)*st i:=by
  obtain⟨_ | k,hk⟩:∃d,D.dist D.root i=d:=⟨_,rfl⟩
  · exact(hr ((D.dist_zero ..).mp hk).symm).elim
  ·
   have:=D.dist_le_n D.root i;have d:=(hp0 i hr).2
   rw[a0 _ i hk n (by omega),t6 hr,a0 k _ (by omega) (k+1) (by omega),a0 k _ (by omega) n (by omega)]
 have hca {W7 w1 W8 w2} (eu:W7=W8) (ew:w1=w2) (a₁:W7⟶w1) (a₂:W8⟶w2):
   c a₁=c a₂:=by subst eu ew;exact hc a₁ a₂
 have ad {i j} (h1:D.dist D.root j=D.dist D.root i+1) (ha:D.adj j i):
   j≠D.root/\par j=i:=by
  have hr:j≠D.root:=λh=>by simp[h,(D.dist_zero ..).mpr] at h1
  exact⟨hr,D.dist_uniq j D.root _ _ (hp0 j hr).1 ha
   (by rw[D.dist_symm,D.dist_symm j];have:=(hp0 j hr).2;omega)
   (by rw[D.dist_symm,D.dist_symm j];omega)⟩
 refine⟨λv=>f n (e v),λ{u w} a=>?_⟩;dsimp only
 have ha:=(hadj u w).mp (.inl ⟨a⟩);rcases D.dist_adj D.root _ _ ha with h1 | h2
 ·
  obtain⟨hr,hp⟩:=ad h1 (D.symm _ _ ha);have hn:zN (e.symm (par (e w))⟶e.symm (e w)):=⟨by simpa[hp] using a⟩
  have aM:st (e w)=c a:=(s8 hn).trans (hca (by simp[hp]) (by simp) hn.some a)
  rw[b0 _ hr,aM,hp]
 ·
  obtain⟨hr,hp⟩:=ad h2 ha;have n1:¬zN (e.symm (par (e u))⟶e.symm (e u)):=by simpa[hp] using a3 u w ⟨a⟩
  have n2:zN (e.symm (e u)⟶e.symm (par (e u))):=⟨by simpa[hp] using a⟩
  have aL:st (e u)=(c a)⁻¹:=
   ((s9 n1).trans (s8 n2)).trans (z5 Inv.inv (hca (by simp) (by simp[hp]) n2.some a))
  rw[b0 _ hr,aL,hp,inv_mul_cancel_right]
lemma i6{V:Type}[Quiver.{1} V]{n:ℕ}(D:aU n)(e:V≃Fin n)(c:∀u v:V,zN (u⟶v)->¬zN (v⟶u))(j:∀u v:V,(zN (u⟶v)\/zN (v⟶u))↔D.adj (e u) (e v)):∃ht:V->ℤ,∀{u w:V},(u⟶w)->ht w=ht u+1:=
 let⟨g,hg⟩:=m1 D e c j (λ_=>Multiplicative.ofAdd (1:ℤ)) λ_ _=>rfl
 ⟨λv=>(g v).toAdd,λa=>z5 Multiplicative.toAdd (hg a)⟩
lemma mI{V:Type}[Quiver.{1} V]{ht:V->ℤ}(hht:∀{u w:V},(u⟶w)->ht w=ht u+1){u w:V}(p:zR u w):ht w=ht u+p.length:=
 by induction p with | nil=>simp | cons _ a ih=>simp[hht a,ih];omega
lemma fv {V:Type}[Quiver.{1} V]{n:ℕ} (D:aU n)
  (c:ph V D.adj):oP V:=
 let⟨e,_,a,j⟩:=c;let⟨ht,h⟩:=i6 D e a j
 λ_ p=>by have:=mI h p;omega
lemma iQ {V:Type}[Quiver.{1} V]{n:ℕ} (D:aU n) (e:V≃Fin n)
  (hsub:∀u v:V,Subsingleton (u⟶v))
  (hasym:∀u v:V,zN (u⟶v)->¬zN (v⟶u))
  (hadj:∀u v:V,(zN (u⟶v)\/zN (v⟶u))↔D.adj (e u) (e v)) (u w:V):
  (∀p:zR u w,p.length=D.dist (e u) (e w))/\Subsingleton (zR u w):=by
 have j {x a b:V} (h1:D.adj (e x) (e a)) (h2:D.adj (e x) (e b))
   (g1:D.dist (e u) (e a)<D.dist (e u) (e x))
   (g2:D.dist (e u) (e b)<D.dist (e u) (e x)):a=b:=
  e.injective (D.dist_uniq _ (e u) _ _ h1 h2 (by rwa[D.dist_symm _ (e u),D.dist_symm (e x)]) (by rwa[D.dist_symm _ (e u),D.dist_symm (e x)]))
 have hl0(m):∀{w}(p:zR u w),p.length=m->p.length=D.dist (e u) (e w):=by
  induction m using v5 with | h m ih=>intro c p g;cases p with
   | nil=>exact((D.dist_zero ..).mpr rfl).symm
   | @cons b _ q a=>
    have hq:=ih q.length (by rw[←g];exact Nat.lt_succ_self _) q rfl;have ha:=(hadj b c).mp (.inl ⟨a⟩);rcases D.dist_adj (e u) _ _ ha with h1|h2
    · change q.length+1=_;omega
    · cases q with
      | nil=>rw[(D.dist_zero ..).mpr rfl] at h2;omega
      | @cons b' _ r a'=>
       have hr:=ih r.length (by rw[←g];exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)) r rfl
       exact(hasym _ _ ⟨a'⟩ ((j (D.symm _ _ ((hadj b' b).mp (.inl ⟨a'⟩))) ha (by change r.length+1=_ at hq;omega) (by omega)).symm▸⟨a⟩)).elim
 have hl{w}(p:zR u w):p.length=D.dist (e u) (e w):=hl0 _ p rfl
 refine⟨hl,⟨λp1 W9=>?_⟩⟩
 induction p1 with
 | nil=>cases W9 with | nil=>rfl | cons q a=>simpa[(D.dist_zero ..).mpr] using hl (q.cons a)
 | @cons b1 c q1 a₁ ih=>cases W9 with
  | nil=>simpa[(D.dist_zero ..).mpr] using hl (q1.cons a₁)
  | @cons b2 _ q2 a₂=>
   obtain rfl:=j (D.symm _ _ ((hadj b1 c).mp (.inl ⟨a₁⟩)))
    (D.symm _ _ ((hadj b2 c).mp (.inl ⟨a₂⟩)))
    (by have:=hl (q1.cons a₁);simp[hl q1] at this;omega)
    (by have:=hl (q2.cons a₂);simp[hl q2] at this;omega)
   rw[ih q2,(hsub b1 c).elim a₁ a₂]
lemma c4 {V:Type}[Quiver.{1} V]{n:ℕ} (D:aU n) (e:V≃Fin n)
  (k:∀u v:V,Subsingleton (u⟶v))
  (j:∀u v:V,zN (u⟶v)->¬zN (v⟶u))
  (hadj:∀u v:V,(zN (u⟶v)\/zN (v⟶u))↔D.adj (e u) (e v))
  {ht:V->ℤ} (c:∀{u w:V},(u⟶w)->ht w=ht u+1) (u w:V):
  ht w-ht u<=D.dist (e w) (e u)/\
   ∀[zI (zR u w)],(card (zR u w):ℤ)=
    if ht w-ht u=D.dist (e w) (e u) then 1 else 0:=by
 have hm (d):∀u,D.dist (e u) (e w)=d->
   ht w-ht u<=d/\(ht w-ht u=d->zN (zR u w)):=by
  induction d with
  | zero=>intro u h;obtain rfl:=e.injective ((D.dist_zero ..).mp h);exact⟨by simp,λ_=>⟨.nil⟩⟩
  | succ d ih=>
   intro u hd;obtain⟨x,ha,hx⟩:=D.dist_step (e u) (e w) λh=>by
    simp[h,(D.dist_zero ..).mpr] at hd
   obtain⟨l,q⟩:=ih (e.symm x) (by simpa using by omega)
   rcases(hadj u (e.symm x)).mpr (by simpa using ha) with h | h <;> obtain⟨a⟩:=h
   · have:=c a;exact⟨by omega,λ_=>⟨a.toPath.comp (q (by omega)).some⟩⟩
   · have:=c a;exact⟨by omega,λ_=>by omega⟩
 obtain⟨hle,heq⟩:=hm _ u rfl;rw[D.dist_symm (e w)]
 obtain⟨hl,hs⟩:=iQ D e k j hadj u w
 refine⟨hle,λ[_]=>?_⟩;split_ifs with h
 · exact z5 Nat.cast (Fintype.card_eq_one_iff.mpr ⟨(heq h).some,λ_=>hs.elim _ _⟩)
 ·
  have:IsEmpty (zR u w):=⟨λp=>h (by have:=mI c p;rw[hl p] at this;omega)⟩
  simp
lemma cK {n:ℕ} (D:aU n):
  ∀t v u,(t<D.dist v u->@aV n D.adj D.decAdj t v u=0)/\(t=D.dist v u->@aV n D.adj D.decAdj t v u=1)
 | 0,v,u=>⟨λh=>t6 λe=>by
    simp[e,(D.dist_zero ..).mpr] at h,λh=>t7 ((D.dist_zero ..).mp h.symm).symm⟩
 | 1,v,u=>⟨λh=>t6 λa=>by
     have:=D.dist_adj u u v a;simp[(D.dist_zero ..).mpr,D.dist_symm u] at this;omega,
    λh=>let⟨w,a,g⟩:=D.dist_step v u λe=>by rw[e,(D.dist_zero ..).mpr rfl] at h;cases h
      t7 (D.symm _ _ (((D.dist_zero w u).mp (by omega))▸a))⟩
 | t+2,v,u=>
  ⟨λh=>by
    let:=D.decAdj
    simp only[aV,(cK D t v u).1 (by omega),sub_zero]
    exact z8 λw _=>if a:D.adj u w then (t7 a).trans
     ((cK D (t+1) v w).1 (by have:=D.dist_adj v u w a;omega)) else t6 a,λh=>by
    let:=D.decAdj;simp only[aV,(cK D t v u).1 (by omega),sub_zero]
    obtain⟨c,j,k⟩:=D.dist_step u v λe=>by simp[e,(D.dist_zero ..).mpr] at h
    rw[D.dist_symm c,D.dist_symm u] at k
    refine(aE c (λw=>if D.adj u w then @aV n D.adj D.decAdj (t+1) v w else 0)
     λw hw=>?_).trans ((t7 j).trans ((cK D (t+1) v c).2 (by omega)))
    by_cases a:D.adj u w
    ·
     rw[t7 a];refine(cK D (t+1) v w).1 ?_
     rcases D.dist_adj v u w a with g | g;· omega
     · exact(hw (D.dist_uniq u v w c a j
       (by rw[D.dist_symm,D.dist_symm u];omega)
       (by rw[D.dist_symm,D.dist_symm u];omega))).elim
    · exact t6 a⟩
lemma hJ {V:Type}[zI V][Quiver.{1} V]{n:ℕ} (D:aU n)
  (e:V≃Fin n) (c:∀u v:V,Subsingleton (u⟶v))
  (hasym:∀u v:V,zN (u⟶v)->¬zN (v⟶u))
  (hadj:∀u v:V,(zN (u⟶v)\/zN (v⟶u))↔D.adj (e u) (e v))
  [zA V][zB V]
  {ht:V->ℤ} (hht:∀{u w:V},(u⟶w)->ht w=ht u+1) (v:V) (r:ℕ) (u:V):
  ((dH (V:=V))^[r] (eI v)) u=if 0<=2*(r:ℤ)+ht u-ht v then
   @aV n D.adj D.decAdj (2*(r:ℤ)+ht u-ht v).toNat (e v) (e u) else 0:=by
 classical
 have cr(a b:V):(card (a⟶b):ℤ)=if zN (a⟶b) then 1 else 0:=by have:=c a b;split_ifs with h <;> [exact z5 Nat.cast (@Fintype.card_unique _ ⟨⟨h.some⟩,λ_=>Subsingleton.elim ..⟩ _);simp[not_nonempty_iff.mp h]]
 have st (x:V->ℤ) (u):dH x u= -x u+(∑w,if zN (u⟶w) then x w else 0) +
   ∑w,if zN (w⟶u) then dH x w else 0:=by
  have hl:eg (V:=V) u=(λa=>if a=u then 1 else 0) +
    ∑w,(card (w⟶u):ℤ)•eg w:=z1 λa=>by
   simp[eg,eE a u,mul_comm]
  change -av x (eg u)=_;rw[hl,eS,Finset.univ.induction_on (motive:=λs=>av x (∑w∈s,(card (w⟶u):ℤ)•eg w)=∑w∈s,av x ((card (w⟶u):ℤ)•eg w)) (by simp[av]) λ_ _ m ih=>by rw[p2 m,p2 m,eS,ih]]
  simp only[fJ,cr,show ∀w,av x (eg w)= -dH x w from λw=>by simp[dH],ite_mul,one_mul,zero_mul,mul_neg,q6]
  have h1:av x (λa=>if a=u then 1 else 0)=x u-∑w,if zN (u⟶w) then x w else 0:=by simp[av,cr]
  rw[h1];ring
 let F (r:ℕ) (a):ℤ:=if 0<=2*(r:ℤ)+ht a-ht v then
  @aV n D.adj D.decAdj (2*(r:ℤ)+ht a-ht v).toNat (e v) (e a) else 0
 induction r generalizing u with
 | zero=>
  obtain⟨hl,hc⟩:=c4 D e c hasym hadj hht v u
  simp only[Function.iterate_zero_apply,eI,hc,D.dist_symm (e u)] at hl ⊢
  symm;change(if 0≤2*(0:ℤ)+ht u-ht v then @aV n D.adj D.decAdj (2*(0:ℤ)+ht u-ht v).toNat (e v) (e u) else 0)=_
  by_cases h0:0≤2*(0:ℤ)+ht u-ht v
  · rw[t7 h0];rcases(by omega:(2*(0:ℤ)+ht u-ht v).toNat≤D.dist (e v) (e u)).lt_or_eq with g|g
    · rw[(cK D _ (e v) (e u)).1 g,t6 (by omega)]
    · rw[(cK D _ (e v) (e u)).2 g,t7 (by omega)]
  · rw[t6 h0,t6 (by omega)]
 | succ r ih=>
  rw[oA]
  obtain⟨a0,_,hM⟩:=Finset.univ.exists_min_image ht ⟨u,mem_univ u⟩
  have go (k):∀a,(ht a-ht a0).toNat=k->dH ((dH)^[r] (eI v)) a=F (r+1) a:=by
   induction k using v5 with
   | h k ik=>
    intro a hk;rw[st];have hwa(w):(if zN (w⟶a) then dH ((dH)^[r] (eI v)) w else 0)=if zN (w⟶a) then F (r+1) w else 0:=by by_cases h:zN (w⟶a) <;> [simp only[t7 h,ik _ (by have:=hht h.some;have:=hM w (mem_univ w);omega) w rfl];simp only[t6 h]]
    simp_rw[ih,hwa]
    set t:ℤ:=2*((r+1:ℕ):ℤ)+ht a-ht v
    have tm (w):(if zN (a⟶w) then F r w else 0) +
      (if zN (w⟶a) then F (r+1) w else 0)=if D.adj (e a) (e w) then
      if 0<=t-1 then @aV n D.adj D.decAdj (t-1).toNat (e v) (e w) else 0 else 0:=by
     by_cases g1:zN (a⟶w)
     · dsimp only[F];rw[if_pos g1,if_neg (hasym a w g1),add_zero,if_pos ((hadj a w).mp (.inl g1)),(by have:=hht g1.some;omega:2*(r:ℤ)+ht w-ht v=t-1)]
     ·
      by_cases g2:zN (w⟶a)
      · dsimp only[F];rw[if_neg g1,if_pos g2,if_pos ((hadj a w).mp (.inr g2)),zero_add,(by have:=hht g2.some;omega:2*((r+1:ℕ):ℤ)+ht w-ht v=t-1)]
      · rw[t6 g1,t6 g2,t6 (mt (hadj a w).mpr (not_or.mpr ⟨g1,g2⟩)),t9]
    rw[add_assoc,<-o1,show(∑w,((if zN (a⟶w) then F r w else 0)+if zN (w⟶a) then F (r+1) w else 0))=_ from zC λw _=>tm w]
    have hs:(∑w,if D.adj (e a) (e w) then if 0<=t-1 then
      @aV n D.adj D.decAdj (t-1).toNat (e v) (e w) else 0 else 0)=if 0<=t-1 then
      ∑j,@ite _ (D.adj (e a) j) (D.decAdj ..) (@aV n D.adj D.decAdj (t-1).toNat (e v) j)
       0 else 0:=by
     by_cases g:0≤t-1 <;> [simp only[t7 g];simp only[t6 g,ite_self,Finset.sum_const_zero]];exact x6 e _ _ λ_=>by split_ifs <;> rfl
    rw[hs];dsimp only[F];rw[(by omega:2*(r:ℤ)+ht a-ht v=t-2)]
    have eq:(if 0≤t-1 then ∑j,@ite _ (D.adj (e a) j) (D.decAdj ..) (@aV n D.adj D.decAdj (t-1).toNat (e v) j) 0 else 0)+-(if 0≤t-2 then @aV n D.adj D.decAdj (t-2).toNat (e v) (e a) else 0)=if 0≤t then @aV n D.adj D.decAdj t.toNat (e v) (e a) else 0:=by
     by_cases h0:t<0;· rw[t6 (by omega),t6 (by omega),t6 (by omega),neg_zero,t9]
     by_cases he:t=0;· rw[t6 (by omega),t6 (by omega),t7 (by omega),neg_zero,t9,(by omega:t.toNat=0),aV,t6 λg=>by cases e.injective g;omega]
     by_cases h1:t=1;· rw[t7 (by omega),t6 (by omega),t7 (by omega),neg_zero,t9,(by omega:(t-1).toNat=0),(by omega:t.toNat=1),aV];simp only[aV];refine(aE (e v) _ λj hj=>by by_cases g:D.adj (e a) j <;> [rw[t7 g,t6 hj];rw[t6 g]]).trans ?_;simp only[↓reduceIte];by_cases g:D.adj (e a) (e v) <;> simp[g]
     rw[t7 (by omega),t7 (by omega),t7 (by omega),(by omega:t.toNat=(t-2).toNat+2),(by omega:(t-1).toNat=(t-2).toNat+1),aV];ring
    linarith
  exact go _ u rfl
lemma jX {V:Type}[zI V][Quiver.{1} V]{n:ℕ} (D:aU n)
  (e:V≃Fin n) (a0:∀u v:V,Subsingleton (u⟶v))
  (c:∀u v:V,zN (u⟶v)->¬zN (v⟶u))
  (hadj:∀u v:V,(zN (u⟶v)\/zN (v⟶u))↔D.adj (e u) (e v))
  [zA V][zB V]
  {ht:V->ℤ} (a3:∀{u w:V},(u⟶w)->ht w=ht u+1):
  let ωV (v):=e.symm (D.opp (e v))
  ∃k:V->ℕ,(∀v,2*(k v:ℤ)=(D.h:ℤ)-2+ht v-ht (ωV v))/\
   (∀v,k v+k (ωV v)=D.h-2)/\
   (∀v r,r<=k v->∀u,0<=((dH (V:=V))^[r] (eI v)) u)/\
   (∀v,(dH (V:=V))^[k v] (eI v)=eg (ωV v))/\
   (∀v r,r<k v->∀w,(dH (V:=V))^[r] (eI v)≠eg w):=by
 intro ωV;let:=D.decAdj;have:=D.Y
 have aM:=jY D.Y D.cheb_top D.cheb_van
 have b0:=lq D.Y aM D.cheb_van
 let sM (v):=(((D.h:ℤ)-2+ht v-ht (ωV v)) / 2).toNat
 have hm (v):2*(sM v:ℤ)=(D.h:ℤ)-2+ht v-ht (ωV v):=by
  have h1:=D.opp_parity (ht ∘ e.symm) (λi j g=>((hadj _ _).mpr (by simpa using g)).imp
   (λ⟨a⟩=>a3 a) λ⟨a⟩=>a3 a) (e v)
  simp only[v7,e.symm_apply_apply] at h1
  have h2:=(c4 D e a0 c hadj a3 v (ωV v)).1
  have h3:=(c4 D e a0 c hadj a3 (ωV v) v).1
  have h4:=D.dist_le_h (e (ωV v)) (e v);have h5:=D.dist_le_h (e v) (e (ωV v))
  dsimp only[sM,ωV] at *;omega
 have hsum (v):sM v+sM (ωV v)=D.h-2:=by
  have h1:=hm v;have h2:=hm (ωV v);have b1:ωV (ωV v)=v:=by simp[ωV,D.I]
  rw[b1] at h2;omega
 have ad (v u) (t:ℕ) (g1:D.h-1<=t) (g2:(t:ℤ)<D.h+ht u-ht (ωV v))
   (g3:(t:ℤ)<=2*D.h-2):@aV n D.adj D.decAdj t (e v) (e u)=0:=by
  by_cases e1:t=D.h-1;· exact e1▸D.cheb_van _ _
  · have:=(c4 D e a0 c hadj a3 (ωV v) u).1;rw[D.dist_symm,e.apply_symm_apply] at this;rw[(by omega:t=D.h+(t-D.h)),b0 _ (by omega),(cK D ..).1 (by omega),neg_zero]
 have aL (v):(dH (V:=V))^[sM v] (eI v)=eg (ωV v):=z1 λu=>by
  obtain⟨hdu,hc⟩:=c4 D e a0 c hadj a3 u (ωV v);have hdu':=(c4 D e a0 c hadj a3 (ωV v) u).1;have:=D.dist_le_h (e (ωV v)) (e u);have:=D.dist_symm (e u) (e (ωV v));rw[hJ D e a0 c hadj a3,eg,hc,(by linarith [hm v]:2*(sM v:ℤ)+ht u-ht v=D.h-2-(ht (ωV v)-ht u)),t7 (by omega)]
  by_cases hs:0<=ht (ωV v)-ht u
  ·
   rw[(by omega:((D.h:ℤ)-2-(ht (ωV v)-ht u)).toNat=D.h-2-(ht (ωV v)-ht u).toNat),aM _ (by omega),<-e.apply_symm_apply (D.opp (e v))]
   have b2:e (ωV v)=D.opp (e v):=e.apply_symm_apply _
   rw[b2] at hdu ⊢
   rcases hdu.lt_or_eq with g | g
   · rw[(cK D ..).1 (by omega),t6 (by omega)]
   · rw[(cK D ..).2 (by omega),t7 g]
  · rw[t6 (by omega)];exact ad v u _ (by omega) (by omega) (by omega)
 have hge (v r) (hr:r<=sM v) (u):0<=((dH (V:=V))^[r] (eI v)) u:=by
  rcases hr.lt_or_eq with hlt | rfl
  ·
   rw[hJ D e a0 c hadj a3];split_ifs with h0
   ·
    by_cases g:(2*(r:ℤ)+ht u-ht v).toNat<D.h-1
    · exact D.cheb_nonneg _ g _ _
    ·
     have:=(c4 D e a0 c hadj a3 (ωV v) u).1
     have:=D.dist_le_h (e u) (e (ωV v));have:=hm v
     rw[ad v u _ (by omega) (by omega) (by omega)]
   · exact le_rfl
  · rw[aL v];exact Nat.cast_nonneg _
 exact⟨sM,hm,hsum,hge,aL,λv r hr w he=>by
  have h1:=hge v (r+1) hr w;rw[oA,he,lI] at h1
  have:0<card (zR w w):=nE ⟨.nil⟩
  simp only[eI,Pi.neg_apply] at h1;omega⟩
lemma jI {V:Type}[zI V][Quiver.{1} V]{n:ℕ} (D:aU n)
  (k:ph V D.adj) [zA V]
  (x:V->ℤ) (hx:x≠0):0<m4 (V:=V) x:=by
 classical
 obtain⟨e,c,hasym,hadj⟩:=k
 have hp:=D.T (x ∘ e.symm) λh=>hx (z1 λu=>by simpa using z9 h (e u))
 have h1:(∑i,(x ∘ e.symm) i ^ 2)=∑u,x u*x u:=x6 e.symm _ _ λ_=>sq _
 have h2:(∑i,∑j,@ite _ (D.adj i j) (D.decAdj i j) ((x ∘ e.symm) i*(x ∘ e.symm) j) 0)=
   2*∑u,∑w,(card (u⟶w):ℤ)*x w*x u:=by
  have cr (a b:V):(if zN (a⟶b) then (1:ℤ) else 0)=card (a⟶b):=by
   have:=c a b;split_ifs with h
   · exact(z5 Nat.cast (@Fintype.card_unique _ ⟨⟨h.some⟩,λ_=>Subsingleton.elim ..⟩ _)).symm
   · simp[not_nonempty_iff.mp h]
  refine(x6 e.symm _ (λu=>∑w,((if zN (u⟶w) then x u*x w else 0)+if zN (w⟶u) then x u*x w else 0)) λi=>x6 e.symm _ _ λj=>?_).trans ?_
  ·
   have hj:(zN (e.symm i⟶e.symm j)∨zN (e.symm j⟶e.symm i))↔D.adj i j:=by simpa only[e.apply_symm_apply] using hadj (e.symm i) (e.symm j)
   by_cases g1:zN (e.symm i⟶e.symm j);· exact(@if_pos _ (D.decAdj i j) (hj.mp (.inl g1)) _ _ _).trans (by rw[t7 g1,t6 (hasym _ _ g1),t9];rfl)
   by_cases g2:zN (e.symm j⟶e.symm i);· exact(@if_pos _ (D.decAdj i j) (hj.mp (.inr g2)) _ _ _).trans (by rw[t6 g1,t7 g2,t8];rfl)
   exact(@if_neg _ (D.decAdj i j) (mt hj.mpr (not_or.mpr ⟨g1,g2⟩)) _ _ _).trans (by rw[t6 g1,t6 g2,t9])
  ·
   simp only[x7,two_mul];rw[o8 (f:=λu w=>if zN (w⟶u) then x u*x w else 0)]
   simp_rw [<-cr];congr 1 <;> refine zC λ_ _=>
    zC λ_ _=>by split_ifs <;> ring
 unfold m4 av;linarith
end
section
variable {K V:Type}[Field K][Quiver.{1} V]
lemma kd{M N:aa K V}(e:aX M N):c8 M=c8 N:=z1 λu=>z5 Nat.cast (e.equiv u).finrank_eq
lemma fV [zI V][zA V]
  [zB V] (c:oP V) (v:V) {m:ℕ}
  (k:∀r<m,∀w,(dH (V:=V))^[r] (eI v)≠eg w) (r:ℕ) (hm:r<=m):
  ab ((aW (K:=K))^[r] (cx v))/\fP ((aW (K:=K))^[r] (cx v))/\
   c8 ((aW (K:=K))^[r] (cx v))=(dH (V:=V))^[r] (eI v)/\
   (r<m->am ((aW (K:=K))^[r] (cx v))):=by
 have np {s:ℕ}{M:aa K V} (hf:ab M) (hi:fP M) (hd:c8 M=(dH)^[s] (eI v))
   (hl:s<m):am M:=by
  by_contra g;obtain⟨w,⟨e⟩⟩:=fD hf hi g
  exact k s hl w (hd.symm.trans ((kd e).trans (kW (K:=K) w)))
 induction r with
 | zero=>
   exact⟨jt v,iT c v,lH v,np (jt v) (iT c v) (lH v)⟩
 | succ r ih=>
  obtain⟨hf,hi,hd,j⟩:=ih (Nat.le_of_succ_le hm);have p:=j hm
  have d':c8 ((aW (K:=K))^[r+1] (cx v))=(dH)^[r+1] (eI v):=by simp only[y9,fs hf p,hd]
  rw[oA] at d' ⊢
  exact⟨aQ hf,iS hf hi p,d',np (aQ hf) (iS hf hi p) d'⟩
lemma kB [zI V][zA V]
  [zB V] (c:oP V) (v w:V) {m:ℕ}
  (a0:∀r<m,∀u,(dH (V:=V))^[r] (eI v)≠eg u)
  (j:(dH (V:=V))^[m] (eI v)=eg w):
  zN (aX ((aW (K:=K))^[m] (cx v)) (aB w)):=by
 obtain⟨hf,hi,hd,_⟩:=fV (K:=K) c v a0 m le_rfl
 have k (x:V):0<card (zR x x):=nE ⟨.nil⟩
 obtain⟨u,⟨e⟩⟩:=fD hf hi λp=>by have h1:=z9 (fs hf p) w;rw[hd,j,lI] at h1;have:=k w;have:(0:ℤ)<=c8 (aW ((aW (K:=K))^[m] (cx v))) w:=Nat.cast_nonneg _;simp only[eI,Pi.neg_apply] at h1;omega
 have heq:eg (V:=V) u=eg w:=
  (kW (K:=K) u).symm.trans ((kd e.symm).trans (hd.trans j))
 have gp (a b) (h:eg (V:=V) a=eg b):zR a b:=
  (Fintype.card_pos_iff.mp (by
   have h1:(card (zR a a):ℤ)=card (zR a b):=
    z9 h a
   have:=k a;omega)).some
 cases gp u w heq with
 | nil=>exact⟨e⟩
 | cons q a=>
  have:=c u ((q.cons a).comp (gp w u heq.symm))
  simp[Path.length_comp] at this
def bt(C:ax K V)(d:ℤ)(M:aa K V):Prop:=zN (aX (a5 C d) M)/\∀n,n≠d->b4 (a5 C n)
lemma d4{E:Type*}[y0 E][t4 K E](h:Subsingleton E):zF K E:=Module.Finite.of_surjective (0:K→ₗ[K]E) λx=>⟨0,h.elim 0 x⟩
lemma gV[zI V][zA V][zB V]{C:ax K V}{d k:ℤ}{M N:aa K V}(hM:ab M)(hC:bt C d M)(he:aX (bo (gk (a5 C k)) (aW (a5 C (k-1)))) N)(hz:∀n≠k,b4 (gk (a5 C n))/\b4 (aW (a5 C (n-1)))):bt (au C) k N:=by
 have hf (n):ab (a5 C n):=if h:n=d then h▸bm hC.1.some.symm hM
  else λu=>d4 (hC.2 n h u)
 exact⟨⟨(bV C k (hf k)).some.trans he⟩,λn hn=>bg (bV C n (hf n)).some.symm λu=>⟨λ_ _=>zP (((hz n hn).1 u).elim ..) (((hz n hn).2 u).elim ..)⟩⟩
lemma i5 [zI V][zA V][zB V]{C:ax K V}{d:ℤ}{v:V}(hC:bt C d (aB (K:=
  K) v)):bt (au C) d (cx v):=by
 have zt (n):b4 (aW (a5 C n)):=if h:n=d then
   bg (iy (h.symm▸hC.1.some.symm)) (d5 (iH v) (gq v))
  else d5 (λu=>d4 (hC.2 n h u))
   λ_ _ φ=>⟨0,(ee (hC.2 n h)).elim _ φ⟩
 exact gV (iH v) hC ((az (cR ..) λu=>
   ⟨λ_ _ h=>zP h ((zt _ u).elim ..),λa=>⟨(a,0),rfl⟩⟩).trans
    ((mv hC.1.some).trans (mb v)))
  λn hn=>⟨(cE λu=>d4 (hC.2 n hn u)).mpr λ_=>ee (hC.2 n hn),zt _⟩
lemma iK[zI V][zA V][zB V]{C:ax K V}{d:ℤ}{M:aa K V}(hM:ab M)(c:am M)(hC:bt C d M):bt (au C) (d+1) (aW M):=by
 have zn (n):b4 (gk (a5 C n)):=if h:n=d then h▸
   (cE (bm hC.1.some.symm hM)).mpr (ie hC.1.some.symm c)
  else (cE λu=>d4 (hC.2 n h u)).mpr λ_=>ee (hC.2 n h)
 exact gV hM hC ((az (cw ..) λu=>
   ⟨λ_ _ h=>zP ((zn _ u).elim ..) h,λb=>⟨(0,b),rfl⟩⟩).trans
    (iy ((ov d 1).symm▸hC.1.some)))
  λn hn=>⟨zn n,d5 (λu=>d4 (hC.2 _ (by omega) u))
   λ_ _ φ=>⟨0,(ee (hC.2 _ (by omega))).elim _ φ⟩⟩
lemma bF [zI V][zA V][zB V] (c:oP V) {C:ax K V}{d:ℤ}{v w:V}{m:ℕ} (j:∀r<m,∀u,(dH (V:=
  V))^[r] (eI v)≠eg u)
  (e:(dH (V:=V))^[m] (eI v)=eg w) (hC:bt C d (aB (K:=K) v)):
  (∀r ≤ m,bt ((au (K:=K))^[r+1] C) (d+r) ((aW)^[r] (cx v)))/\
   bt ((au (K:=K))^[m+1] C) (d+m) (aB w):=by
 have ha (r) (hr:r<=m):bt ((au)^[r+1] C) (d+r) ((aW)^[r] (cx v)):=by
  induction r with
  | zero=>simpa using i5 hC
  | succ r ih=>
   obtain⟨hf,_,_,k⟩:=fV (K:=K) c v j r (by omega)
   simpa[y9,add_assoc] using iK hf (k hr) (ih (by omega))
 exact⟨ha,⟨⟨(ha m le_rfl).1.some.trans (kB c v w j e).some⟩,(ha m le_rfl).2⟩⟩
lemma gD [zI V][zA V][zB V] (c:oP V) {h:ℕ}{ωV:V->V}{sliceM:V->ℕ} (e:∀v,ωV (ωV v)=v) (hsum:∀v,sliceM v+sliceM (ωV v)=h-2) (hh:2<=h) (hne:∀v r,r<sliceM v->∀u,(dH (V:=
  V))^[r] (eI v)≠eg u)
  (htop:∀v,(dH (V:=V))^[sliceM v] (eI v)=eg (ωV v)) (v:V):
  (∀q:ℕ,bt ((au (K:=K))^[q*h] (ba 0 (aB v))) (q*((h:ℤ)-2)) (aB v))/\
  (∀q r,r<=sliceM v->bt ((au (K:=K))^[q*h+1+r] (ba 0 (aB v))) (q*((h:ℤ)-2)+r) ((aW (K:=K))^[r] (cx v)))/\
  (∀q r,r<=sliceM (ωV v)->bt ((au (K:=K))^[q*h+sliceM v+2+r]
    (ba 0 (aB v))) (q*((h:ℤ)-2)+sliceM v+r)
    ((aW (K:=K))^[r] (cx (ωV v)))):=by
 have hq (q:ℕ):bt ((au (K:=K))^[q*h] (ba 0 (aB v))) (q*((h:ℤ)-2)) (aB v):=by
  induction q with
  | zero=>simpa using ⟨⟨cp 0 (aB v)⟩,λn g=>dv 0 n g _⟩
  | succ q ih=>
   have s2:=(bF c (hne (ωV v)) (htop (ωV v))
    (bF c (hne v) (htop v) ih).2).2
   have:=hsum v
   have he:sliceM (ωV v)+1+(sliceM v+1+q*h)=(q+1)*h:=by
    have:(q+1)*h=q*h+h:=by ring
    omega
   rw[e v,<-v3,<-v3,Nat.add_assoc,he] at s2
   convert s2 using 1;push_cast;linarith [show(sliceM v:ℤ)+sliceM (ωV v)=h-2 by omega]
 refine⟨hq,λq r hr=>?_,λq r hr=>?_⟩
 · simpa[<-v3,(by omega:r+1+q*h=q*h+1+r)] using
   (bF c (hne v) (htop v) (hq q)).1 r hr
 ·
  have s2:=(bF c (hne (ωV v)) (htop (ωV v))
   (bF c (hne v) (htop v) (hq q)).2).1 r hr
  simpa[<-v3,(by
   omega:r+1+(sliceM v+1+q*h)=
   q*h+sliceM v+2+r)] using s2
def l1 {C D:ax K V} (φ:aq C D)
  (hb:∀m u,oN ((φ.f m).p u)) (n:ℤ):aX (a5 C n) (a5 D n):=
 let e (m u):=nU ((φ.f m).p u) (hb m u)
 have cm (m u x):=z5 (λk:a6 _ _=>k.p u x) (φ.C m)
 have hds (u z):(φ.f n).p u ((aK C n).p u z)=
   (aK D n).p u ((φ.f (n+1)).p u z):=
  ((by
   rintro _ _ rfl _;rfl:∀{a b}(h:a=b) y,(φ.f b).p u ((a4 (F:=C.o) h).p u y)=
   (a4 (F:=D.o) h).p u ((φ.f a).p u y)) (ov n 1) _).trans
    (z5 _ (cm _ u z).symm)
 az ⟨λu=>mapQ _ _ (((φ.f n).p u).restrict λ_ hx=>
   (cm n u _).trans ((z5 _ hx).trans ((φ.f (n-1)).p u).map_zero))
   λ_ hmr=>let⟨z,hz⟩:=nv hmr
    nw ⟨(φ.f _).p u z,oq ((hds u z).symm.trans (z5 _ (z5 Subtype.val hz)))⟩,λev=>nZ λx=>z5 (zK _) (oq ((φ.f n).C ev x.1))⟩
  λu=>⟨o0 λa b h=>by
    obtain⟨w,hw⟩:=nv ((nX _).mp h)
    exact(nX _).mpr<|nw
     ⟨(e _ u).symm w,oq<|(e n u).injective<|by
     change (φ.f n).p u ((aK C n).p u ((e (n+1) u).symm w))=(φ.f n).p u (a.1-b.1)
     rw[hds,show(φ.f (n+1)).p u ((e (n+1) u).symm w)=w from (e (n+1) u).apply_symm_apply w,r4]
     exact z5 Subtype.val hw⟩,nZ λy=>⟨Submodule.Quotient.mk ⟨(e n u).symm y.1,(e (n-1) u).injective<|by
     change (φ.f (n-1)).p u ((C.d n).p u ((e n u).symm y.1))=(φ.f (n-1)).p u 0
     have c:(φ.f (n-1)).p u ((C.d n).p u ((e n u).symm y.1))=
      (D.d n).p u ((φ.f n).p u ((e n u).symm y.1)):=(cm n u _).symm
     rw[t5,c]
     exact(z5 ((D.d n).p u) ((e n u).apply_symm_apply y.1)).trans y.2⟩,z5 (zK _) (oq ((e n u).apply_symm_apply y.1))⟩⟩
lemma fc [zI V][zE V][zA V]
  [zB V][zG V]
  (v:V) (s:ℕ) (n:ℤ):
  zN (aX (cA v (ap ((aj (K:=K))^[s] (a9 0 (cz (V:=V)))) n))
    (a5 ((au (K:=K))^[s] (ba 0 (aB v))) n)):=by
 let φ:aq (aH v (a9 0 (cz (K:=K) (V:=V)))) (ba 0 (aB v)):=
  ⟨λm=>if h:m=0 then (a4 h.symm).comp ((gP v).hom.comp (a4 h))
    else ⟨λ_=>0,λ_ _=>(t5 _).symm⟩,λm=>a6.ext<|z1 λu=>nM λ_=>by
     let g:a6 ((aH v (a9 0 (cz (K:=K) (V:=V)))).o (m-1))
         ((ba 0 (aB v)).o (m-1)):=
       if h:m-1=0 then (a4 h.symm).comp ((gP v).hom.comp (a4 h))
       else ⟨λ_=>0,λ_ _=>(t5 _).symm⟩
     exact(g.p u).map_zero.symm⟩
 have c (r:ℕ):∃ χ:aq
      (aH v ((aj (K:=K))^[r] (a9 0 (cz (V:=V)))))
      ((au (K:=K))^[r] (ba 0 (aB v))),∀m u,oN ((χ.f m).p u):=by
  induction r with
  | zero=>
    refine⟨φ,λm u=>?_⟩;dsimp only[φ];split_ifs with h
    · subst h;exact((gP v).equiv u).bijective
    · have s1:Subsingleton (((aH v (a9 0 (cz (K:=K) (V:=V)))).o m).S u):=by
        change Subsingleton ((if m=0 then cz (K:=K) else dM).S u v)
        rw[t6 h];exact b5 u v
      have s2:Subsingleton (((ba 0 (aB (K:=K) v)).o m).S u):=by
        change Subsingleton ((if m=0 then aB (K:=K) v else mD).S u)
        rw[t6 h];change Subsingleton PUnit;infer_instance
      exact⟨λ_ _ _=>s1.elim ..,λy=>⟨0,s2.elim _ y⟩⟩
  | succ r ih=>
    obtain⟨χ,hχ⟩:=ih;rw[oA,oA]
    let ψ:=dQ χ
    exact⟨⟨λm=>⟨λu=>(ψ.f m).p u,λe x=>(ψ.f m).C e x⟩,λm=>a6.ext<|z1 λu=>nM λx=>(z5 (λk:a6 _ _=>k.p u x) (ψ.C m)).trans<|zP rfl (z2 λa q=>z5 ((χ.f (m-1-1)).p a.2.1) (t8 _).symm)⟩,λm _=>((Equiv.piCongrRight λW5=>Equiv.piCongrRight λ_=>
        .ofBijective _ (hχ m W5)).prodCongr (Equiv.piCongrRight λa=>
        Equiv.piCongrRight λ_=> .ofBijective _ (hχ (m-1) a.2.1))).bijective⟩
 obtain⟨χ,hχ⟩:=c s
 exact⟨(b6 v _ n).symm.trans (l1 χ hχ n)⟩
lemma eQ{V:Type}[Quiver.{1} V]{n}{a:Fin n->Fin n->Prop}(c:ph V a):ph (OppV V) a:=
 let⟨e,s1,s2,s3⟩:=c
 ⟨(⟨OppV.val,OppV.mk,λ_=>rfl,λ_=>rfl⟩:OppV V≃V).trans e,λx y=>s1 y.1 x.1,λx y=>s2 y.1 x.1,λx y=>or_comm.trans (s3 x.1 y.1)⟩
lemma jr{V:Type}[Quiver.{1} V](hD:pj V):pj (OppV V):=hD.imp (λ⟨n,h,o⟩=>⟨n,h,eQ o⟩)<|Or.imp (λ⟨n,h,o⟩=>⟨n,h,eQ o⟩)<|Or.imp eQ<|Or.imp eQ eQ
lemma ke {V:Type}[zI V][Quiver.{1} V]:
  w6 (OppV V)=w6 V:=by
 classical
 have hi {k} (a:Fin k->Fin k->Prop):
   ph (OppV V) a↔ph V a:=
  ⟨λ⟨e,s1,s2,s3⟩=>⟨(⟨OppV.mk,OppV.val,λ_=>rfl,λ_=>rfl⟩:V≃OppV V).trans e,λu v=>s1 ⟨v⟩ ⟨u⟩,λu v=>s2 ⟨v⟩ ⟨u⟩,λu v=>or_comm.trans (s3 ⟨u⟩ ⟨v⟩)⟩,eQ⟩
 have he{k}(a:Fin k->Fin k->Prop):v9 (OppV V) a=v9 V a:=propext (hi a)
 simp only[dynkinCoxeterNumber,he]
lemma l9 [zI V][zE V][zB V]
  [zG V][∀a b:OppV V,zI (zR a b)]
  {n:ℕ} (D:aU n) (ho:ph V D.adj) {Y:QB K V}
  (hcol:∀v,zN (aX (cA v Y) (aB v)))
  (hrow:∀u,zN (aX (cA (⟨u⟩:OppV V) (gU Y)) (aB ⟨u⟩))):
  zN (d0 Y (cz (K:=K) (V:=V))):=by
 classical
 obtain⟨e,a0,j,a3⟩:=ho;let φ (v):=(hcol v).some;let x (v):=(φ v).inv.p v (dm .nil)
 have b0 {u v} (p:zR u v) (z:Y.S u v):∃c:K,z=c•(cA v Y).aP p (x v):=
  ⟨(φ v).hom.p u z p,((φ v).equiv u).injective<|by
   change (φ v).hom.p u z=(φ v).hom.p u (_•(cA v Y).aP p (x v))
   rw[s7,(φ v).hom.comm_path,show(φ v).hom.p v (x v)=dm .nil from (φ v).right_inv v _,e6,p.comp_nil]
   exact z1 λq=>by
    rw[(iQ D e a0 j a3 u v).2.elim q p];change (φ v).hom.p u z p=(φ v).hom.p u z p*dm (K:=K) p p
    unfold dm;rw[if_pos rfl,mul_one]⟩
 have b3 {u v} (p:zR u v):(cA v Y).aP p (x v)≠0:=λh=>
  one_ne_zero (α:=K)<|by
   have:(dm p:(aB (K:=K) v).S u)=0:=((φ v).equiv u).symm.injective<|by
    change (φ v).inv.p u (dm p)=(φ v).inv.p u 0
    rw[t5,<-h,<-p.comp_nil,<-e6];exact(φ v).inv.comm_path p _
   simpa[dm] using z9 this p
 have hu {v1 v2} (a:v1⟶v2):∃c:Kˣ,Y.R a v1 (x v1)=(c:K)•Y.L a v2 (x v2):=by
  obtain⟨c,hc⟩:=b0 a.toPath (Y.R a v1 (x v1))
  have aL:(cA v2 Y).aP a.toPath (x v2)=Y.L a v2 (x v2):=
   ((cA v2 Y).actPath_cons .nil a (x v2)).trans ((cA v2 Y).actPath_nil _)
  rw[aL] at hc
  refine⟨Units.mk0 c λh0=>?_,hc⟩
  let ψ:=(hrow v1).some;let ao:(⟨v2⟩:OppV V)⟶⟨v1⟩:=a
  have hr:=z9 (ψ.hom.C ao (x v1)) ao.toPath
  have hz:Y.R a v1 (x v1)=0:=
   hc.trans ((z5 (· • Y.L a v2 (x v2)) h0).trans (zero_smul K _))
  change ψ.hom.p ⟨v2⟩ (Y.R a v1 (x v1)) ao.toPath=_ at hr
  have bd:ψ.hom.p ⟨v2⟩ (Y.R a v1 (x v1)) ao.toPath=0:=
   z9 ((z5 (ψ.hom.p ⟨v2⟩) hz).trans (ψ.hom.p ⟨v2⟩).map_zero) ao.toPath
  rw[bd] at hr
  have b1:(0:K)=∑q:zR (⟨v1⟩:OppV V) ⟨v1⟩,if ao.toPath.comp q=ao.toPath then ψ.hom.p ⟨v1⟩ (x v1) q else 0:=
   hr.trans (zC λq _=>ite_dec _ _)
  clear hr;rename' b1=>hr
  rw[aE (.nil:zR (⟨v1⟩:OppV V) ⟨v1⟩)
   (λq=>if ao.toPath.comp q=ao.toPath then ψ.hom.p ⟨v1⟩ (x v1) q else 0)
   (λq hq=>t6 λg=>hq (by cases q with
    | nil=>rfl
    | cons r _=>simpa[Path.length_comp] using z5 Path.length g)),t7 ao.toPath.comp_nil] at hr
  refine b3 (.nil:zR v1 v1) ?_
  rw[(cA v1 Y).actPath_nil]
  refine(ψ.equiv ⟨v1⟩).injective ((z1 λq=>?_).trans (t5 _).symm)
  cases q with
  | nil=>exact hr.symm
  | cons r b=>
   have ad:∀{w1 w2:OppV V}(p:zR w1 w2),(a7 p).length=p.length:=by
    intro _ _ p;induction p with
    | nil=>simp[a7]
    | cons _ _ ih=>simp[a7,Path.length_comp,ih];omega
   have ha:=fv D ⟨e,a0,j,a3⟩ v1 (a7 (r.cons b))
   rw[ad] at ha;simp at ha
 obtain⟨g,hg⟩:=m1 D e j a3 (λa=>(hu a).choose)
  λa b=>by cases(a0 _ _).elim a b;rfl
 let y (v):=(g v:K)•x v
 have aM {W7 W8 v1 v2} (p:zR W7 W8) (a:v1⟶v2):∀z,Y.R a W7 ((cA v1 Y).aP p z)=(cA v2 Y).aP p (Y.R a W8 z):=by
  induction p with
  | nil=>
   intro z
   exact(z5 (Y.R a W7) ((cA v1 Y).actPath_nil z)).trans ((cA v2 Y).actPath_nil (Y.R a W7 z)).symm
  | cons r b ih=>
   intro z
   exact(z5 (Y.R a W7) ((cA v1 Y).actPath_cons r b z)).trans<|(ih _).trans<|(z5 ((cA v2 Y).aP r) (Y.C b a z).symm).trans ((cA v2 Y).actPath_cons r b (Y.R a _ z)).symm
 let Yf (w):=(bu w (cA w Y)).symm (x w)
 have heq (v):Yf v=(φ v).inv:=(bu v _).injective ((bu v _).apply_symm_apply _)
 refine⟨(cX ⟨λu v=>(g v:K)•(Yf v).p u,λa v f=>by
   change (g v:K)•(Yf v).p _ ((cz (K:=K)).L a v f)=Y.L a v ((g v:K)•(Yf v).p _ f)
   have b2:(cz (K:=K)).L a v f=(aB v).act a f:=
    z1 λq=>zC λ_ _=>ite_dec _ _
   rw[b2]
   exact(z5 ((g v:K) • ·) ((Yf v).C a f)).trans ((Y.L a v).map_smul (g v:K) _).symm,λ{v1 v2} a u f=>by
   have hv {w} (k:(cz (K:=K)).S u w):(g w:K)•(Yf w).p u k=
     ∑p,k p•(cA w Y).aP p (y w):=
    Finset.smul_sum.trans<|zC λp _=>(smul_comm (g w:K) (k p) _).trans<|z5 (k p • ·) (((cA w Y).aP p).map_smul (g w:K) (x w)).symm
   change (g v2:K)•(Yf v2).p u ((cz (K:=K)).R a u f)=Y.R a u ((g v1:K)•(Yf v1).p u f)
   rw[hv,hv]
   refine Eq.trans ?_ (s6 (Y.R a u) (λp=>f p•(cA v1 Y).aP p (y v1)) univ).symm
   have hl:(∑W9:zR u v2,((cz (K:=K)).R a u f W9)•
     (cA v2 Y).aP W9 (y v2))=
     ∑W9:zR u v2,∑p1:zR u v1,(if p1.cons a=W9 then f p1 else 0)•(cA v2 Y).aP W9 (y v2):=
    zC λW9 _=>(z5 (· • _) (zC λp1 _=>ite_dec _ _)).trans (Finset.sum_smul ..)
   rw[hl,o8]
   refine zC λp1 _=>
    (aE (p1.cons a) (λW9=>
      (if p1.cons a=W9 then f p1 else 0)•(cA v2 Y).aP W9 (y v2))
     λ_ h=>by rw[t6 h.symm,zero_smul]).trans ?_
   rw[t7 rfl]
   refine Eq.trans ?_ ((Y.R a u).map_smul (f p1) ((cA v1 Y).aP p1 (y v1))).symm
   rw[aM,(cA v2 Y).actPath_cons]
   refine z5 (f p1•(cA v2 Y).aP p1 ·) ?_
   exact((Y.L a v2).map_smul (g v2:K) (x v2)).trans<|(z5 (· • Y.L a v2 (x v2)) (z5 Units.val (hg a))).trans<|(mul_smul (g v1:K) ((hu a).choose:K) _).trans<|((z5 ((g v1:K) • ·) (hu a).choose_spec).symm).trans ((Y.R a v1).map_smul (g v1:K) (x v1)).symm⟩
  λu v=>⟨λa b h=>by
    change (g v:K)•(Yf v).p u a=(g v:K)•(Yf v).p u b at h
    rw[heq v] at h
    exact((φ v).equiv u).symm.injective (smul_right_injective _ (g v).ne_zero h),λz=>⟨(((g v)⁻¹: Kˣ):K)•(φ v).hom.p u z,by
    change (g v:K)•(Yf v).p u ((((g v)⁻¹: Kˣ):K)•(φ v).hom.p u z)=z
    rw[heq v,((φ v).inv.p u).map_smul,smul_smul,Units.mul_inv,one_smul]
    exact(φ v).left_inv u z⟩⟩).symm⟩
lemma ey [zI V][zE V][zA V]
  [zB V][zG V]
  (hD:pj V):
  be ((aj (K:=K))^[w6 V] (a9 0 (cz (V:=V))))
   (a9 ((w6 V:ℤ)-2) cz):=by
 classical
 have hc (W:Type) [zI W][zE W][Quiver.{1} W][∀u v:W,zI (u⟶v)]
   [∀u v:W,zI (zR u v)][∀u v:W,zE (zR u v)]
   (hW:pj W):
   let C:=(aj (K:=K))^[w6 W] (a9 0 (cz (V:=W)))
   (∀v,zN (aX (cA v (ap C (w6 W-2))) (aB v)))/\
   ∀n≠(w6 W:ℤ)-2,ay (ap C n):=by
  obtain⟨_,_,D,ho,hh,_⟩:=co hW;obtain⟨e,s1,s2,s3⟩:=ho
  obtain⟨ht,a3⟩:=i6 D e s2 s3
  obtain⟨_,_,hsum,_,c,a0⟩:=jX D e s1 s2 s3 a3
  have ho1 (v):=(gD (K:=K) (fv D ⟨e,s1,s2,s3⟩)
   (λ_=>by simp[D.I]) hsum D.Y a0 c v).1 1
  have w (v:W):bt ((au (K:=K))^[w6 W] (ba 0 (aB v))) ((w6 W:ℤ)-2) (aB v):=by simpa only[Nat.one_mul,Nat.cast_one,one_mul,hh] using ho1 v
  clear ho1;rename' w=>ho1
  exact⟨λv=>⟨(fc v _ _).some.trans (ho1 v).1.some⟩,λn hn u v=>bg (fc v _ n).some.symm ((ho1 v).2 n hn) u⟩
 have hL:=hc V hD;have hR:=hc (OppV V) (jr hD)
 set h:=w6 V;set d:ℤ:=h-2
 set C:=(aj (K:=K))^[h] (a9 0 (cz (V:=V)))
 have j:=cN C d hL.2
 have hsw:be (a9 d (gU (ap C d))) ((aj)^[h] (a9 0 (cz (V:=OppV V)))):=
  .trans _ _ _ (.symm _ _ (cQ d _)) (.trans _ _ _ (swapCB_qeqB_iff.mpr (.symm _ _ j))
   (.trans _ _ _ (swapCB_qeqB_iff.mpr (.symm _ _ (eY h)))
    (.trans _ _ _ ((by
     intro k;induction k with
     | zero=>exact .refl _
     | succ k ih=>
      simp only[y9]
      exact .trans _ _ _ (gj _) (bH ih):
     ∀k,be (f6 ((aR)^[k] (a9 0 cz))) ((aj)^[k] (f6 (a9 0 cz)))) h) (bv h
     (.trans _ _ _ (cQ 0 _) (bi 0 k3))))))
 obtain⟨_,_,D,ho,_⟩:=co hD
 exact .trans _ _ _ j<|bi d (l9 D ho hL.1 λu=>
  ⟨(fj ⟨u⟩ ((aN d _).some.symm.trans (cv hsw d).some)).trans
   (by simpa only[ke] using (hR.1 ⟨u⟩).some)⟩).some
lemma dT[zI V][zE V][zA V][zB V][zG V](hD:pj V)(X:QB K V)(hX:∀u v,zF K (X.S u v)):be ((aD (K:=
  K))^[w6 V] (a9 0 X)) (a9 (2*((w6 V:ℤ)-2)) X):=
 gz (ey hD)
  (by
    intro c
    simpa only[ke] using
     @ey K (OppV V) _ _ _ _ _ _ c (jr hD)) X hX
end
section
variable {K V:Type}[Field K][Quiver.{1} V]
def cY[zI V][zA V][zB V](X:QB K V):Fin 3:=
 open scoped Classical in if ¬ay (bY X 0) then 0 else if ¬ay (bY X 1) then 1 else 2
def m7[zI V][zA V][zB V](X:QB K V):QB K V:=bY X (cY X)
def bL[zI V][zE V][zA V][zB V](t:ℕ):QB K V:=
 open scoped Classical in (m7 (K:=K) (V:=V))^[t] cz
def eG[zI V][zA V][zB V](X:QB K V):Prop:=¬ay (bY X (cY X))/\∀j:Fin 3,j≠cY X->ay (bY X j)
lemma cP[zI V][zA V][zB V](X:QB K V)(j:Fin 3)(hj:j.1<(cY X).1):ay (bY X j):=by
 classical unfold cY at hj
 by_cases h0:¬ay (bY X 0)
 · rw[t7 h0] at hj;cases hj
 ·
  rw[t6 h0] at hj
  by_cases h1:¬ay (bY X 1)
  · rw[t7 h1] at hj;exact(ot (by change j.1<1 at hj;omega):j=0).symm▸not_not.mp h0
  ·
   rw[t6 h1] at hj
   rcases(by change j.1<2 at hj;omega:j.1=0\/j.1=1) with h | h
   · exact(ot h:j=0).symm▸not_not.mp h0
   · exact(ot h:j=1).symm▸not_not.mp h1
lemma kG{E:Type*}[y0 E][t4 K E](S:Submodule K E)(h:Subsingleton E):Subsingleton (E⧸S):=⟨o0 λa b=>z5 (zK S) (h.elim a b)⟩
lemma fo[zI V][zA V][zB V]{X:QB K V}(hX:∀u v,zF K (X.S u v))(k:Fin 3)(u v:V):zF K ((bY X k).S u v):=me hX k u v
lemma bz[zI V][zE V][zA V][zB V](t:ℕ)(u v:V):zF K ((bL (K:=
  K) (V:=V) t).S u v):=by
 induction t generalizing u v with
 | zero=>classical exact nn u v
 | succ t ih=>rw[bL,oA];exact me ih _ u v
lemma ka [zI V][zE V]
  {M N:ModuleCat.{1} (w3 K V)ᵐᵒᵖ} (e:M≅N) (i:ℕ):
  Subsingleton (zX M (oQ K V) i)↔
   Subsingleton (zX N (oQ K V) i):=by
 have h {A B:ModuleCat.{1} (w3 K V)ᵐᵒᵖ} (g:A≅B)
   [Subsingleton (zX A (regularRightEnv K V) i)]:
   Subsingleton (zX B (oQ K V) i):=⟨λa b=>by
  have l (c:zX B (oQ K V) i):
    (Ext.mk₀ g.inv).comp ((Ext.mk₀ g.hom).comp c (t8 i))
    (t8 i)=c:=by
   rw[<-Ext.comp_assoc _ _ _ (t8 0) (t8 i) (t8 i),Ext.mk₀_comp_mk₀,g.inv_hom_id,Ext.mk₀_id_comp]
  rw[<-l a,<-l b,Subsingleton.elim ((Ext.mk₀ g.hom).comp a _) _]⟩
 exact⟨λ_=>h e,λ_=>h e.symm⟩
def mA [zI V][zE V]
  {M N:ModuleCat.{1} (w3 K V)ᵐᵒᵖ} (e:M≅N) (i:ℕ):
  oS K V M i≅oS K V N i:=by
 let c {A B:ModuleCat.{1} (w3 K V)ᵐᵒᵖ} (f:A⟶B):
   oS K V A i⟶oS K V B i:=
  ModuleCat.ofHom ⟨⟨λφ=>⟨φ.1.comp ((Ext.mk₀ f).precompOfLinear K _ (t8 i))⟩,λ_ _=>rfl⟩,λr φ=>z5 pe<|nM λα=>z5 φ.1 (Ext.comp_assoc _ α _ (t8 i) (t9 i) (t8 i))⟩
 have j {A B:ModuleCat.{1} (w3 K V)ᵐᵒᵖ} (f:A⟶B) (g:B⟶A)
   (h:f≫g= 𝟙 A):c f≫c g= 𝟙 _:=
  ok<|nM λφ=>z5 pe<|nM λα=>
   z5 φ.1<|by change (Ext.mk₀ f).comp ((Ext.mk₀ g).comp α (t8 i)) (t8 i)=α;rw[<-Ext.comp_assoc _ _ _ (t8 0) (t8 i) (t8 i),Ext.mk₀_comp_mk₀,h,Ext.mk₀_id_comp]
 exact⟨c e.hom,c e.inv,j _ _ e.hom_inv_id,j _ _ e.inv_hom_id⟩
lemma dK[zI V][zE V]{M N:ModuleCat.{1} (w3 K V)ᵐᵒᵖ}(e:M≅N):bimoduleGrade K V M=bimoduleGrade K V N:=by simp only[bimoduleGrade,<-not_subsingleton_iff_nontrivial,ka e]
lemma jq[zI V][zE V]{M N:ModuleCat.{1} (w3 K V)ᵐᵒᵖ}(e:M≅N):v8 K V M↔v8 K V N:=by unfold v8 w4;rw[dK e];simp only[<-not_subsingleton_iff_nontrivial,ka e]
def lX[zI V][zE V]{M N:ModuleCat.{1} (w3 K V)ᵐᵒᵖ}(e:M≅N):gradeDual K V M≅gradeDual K V N:=eqToIso (z5 (oS K V M) (dK e)) ≪≫mA e _
lemma et[zI V][zE V][zA V][zB V](X:QB K V)(_:∀u v,zF K (X.S u v))(k:Fin 3):ay (bY X k)↔Subsingleton (zX (toMod X) (oQ K V) k.1):=by
 classical rw[<-not_iff_not,not_subsingleton_iff_nontrivial]
 exact(bN X k).symm
lemma fG[zI V][zA V][zB V]{X:QB K V}(c:∃k,¬ay (bY X k)):¬ay (bY X (cY X)):=by
 classical obtain⟨k,hk⟩:=c;unfold cY
 by_cases h0:¬ay (bY X 0);· rwa [t7 h0]
 ·
  rw[t6 h0]
  by_cases h1:¬ay (bY X 1);· rwa [t7 h1]
  ·
   rw[t6 h1];fin_cases k
   · exact absurd hk h0
   · exact absurd hk h1
   · exact hk
lemma iU[zI V][zE V][zA V][zB V](X:QB K V)(hX:∀u v,zF K (X.S u v))(c:∃k:Fin 3,¬ay (bY X k)):w4 K V (toMod X)=(cY X).1/\ (v8 K V (toMod X)↔eG X)/\ zN (toMod (m7 X)≅gradeDual K V (toMod X)):=by
 classical
 have hg:=(bN X (cY X)).mpr (fG c)
 have hge:w4 K V (toMod X)=(cY X).1:=
  le_antisymm (Nat.sInf_le hg)<|le_csInf ⟨_,hg⟩ λm hm=>Nat.le_of_not_lt λhl=>
   not_subsingleton_iff_nontrivial.mpr hm
    ((et X hX ⟨m,by omega⟩).mp (cP X ⟨m,by omega⟩ hl))
 refine⟨hge,?_,⟨((ef X).2 (cY X)).some.trans (eqToIso (z5 (oS K V _) hge.symm))⟩⟩
 unfold v8 eG;rw[hge,bN]
 exact and_congr_right λ_=>⟨λh j e=>(et X hX j).mpr (h j.1 (e ∘ ot)),λh i hi=>if h3:i<3 then (et X hX ⟨i,h3⟩).mp
   (h ⟨i,h3⟩ (hi ∘ z5 Fin.val)) else (ef X).1 i (by omega)⟩
lemma ki [zI V][zE V][zA V][zB V](hne:∀{X:QB K V},(∀u v,zF K (X.S u v))->¬ay X->∃k,¬ay (bY X k)) (hnz:∀s,¬ay (bL (K:=
  K) (V:=V) s)) (t:ℕ):
  zN (toMod (bL (K:=K) (V:=V) t)≅w5 K V t):=by
 induction t with
 | zero=>classical exact m2
 | succ t ih=>
  rw[bL,oA];dsimp only[w5,iterGradeDual];rw[oA]
  exact⟨(iU _ (bz t) (hne (bz t) (hnz t))).2.2.some.trans (lX ih.some)⟩
lemma bB[zI V][zA V][zB V](hD:pj V){X:QB K V}(hX:∀u v,zF K (X.S u v))(w:¬ay X):∃k:Fin 3,¬ay (bY X k):=by
 classical
 by_contra hall;simp only[not_exists,not_not] at hall
 have hz0 (n:ℤ):ay (ap (a9 0 (dM (K:=K) (V:=V))) n):=
  if h:n=0 then by subst h;exact(bl (aN 0 _).some).mpr b5
  else cq 0 n h _
 have qz (C:ac K V) (hC:∀n,ay (ap C n)):be C (a9 0 dM):=
  .trans _ _ _ (cN C 0 λn _=>hC n)<|bi 0<|cX
    ⟨λ_ _=>0,λ_ _ _=>(t5 _).symm,λ_ _ _=>(t5 _).symm⟩
    λu v=>⟨λ_ _ _=>(hC 0 u v).elim _ _,λy=>⟨0,(b5 u v).elim _ y⟩⟩
 have znk (k:Fin 3):ay (bY (dM (K:=K) (V:=V)) k):=λu v=>by
  have e:Subsingleton ((e9 (dr (dM (K:=K) (V:=V)))).S u v):=
   ⟨λ_ _=>z4 λ_ _ _ _=>(b5 _ _).elim _ _⟩
  have s10:Subsingleton ((k4 (e8 (dr (dM (K:=K) (V:=V))))
    (e9 (dq dM))).S u v):=
   ⟨λ_ _=>zP
    (z4 λ_ _ _ _=>(b5 _ _).elim _ _)
    (z4 λ_ _ _ _=>(b5 _ _).elim _ _)⟩
  have s11:Subsingleton ((e8 (dq (dM (K:=K) (V:=V)))).S u v):=
   ⟨λ_ _=>z4 λ_ _ _ _=>(b5 _ _).elim _ _⟩
  rcases k with ⟨_ | _ | _ | k,hk⟩
  · exact kG _ e
  · exact kG _ ⟨λ_ _=>oq (s10.elim _ _)⟩
  · exact⟨λ_ _=>oq (s11.elim _ _)⟩
  · omega
 have h0 (m:ℕ):be ((aD (K:=K))^[m+1] (a9 0 X)) (a9 0 dM):=by
  induction m with
  | zero=>exact .trans _ _ _ (gZ X 0 λj _=>hall j) (qz _ λn=>
    if h:n=0 then by subst h;exact(bl (aN 0 _).some).mpr (hall 0)
    else cq 0 n h _)
  | succ m ih=>
   rw[oA];refine .trans _ _ _ (gJ ih) (qz _ λn=>?_)
   obtain⟨hH,c⟩:=cO (dM (K:=K) (V:=V))
   by_cases h:0<=n/\n<3
   ·
    let k:Fin 3:=⟨n.toNat,by omega⟩
    have a0:(k.1:ℤ)=n:=by dsimp[k];omega
    rw[<-a0];exact(bl (hH k).some).mpr (znk k)
   · exact c n (by omega) (by omega) (by omega)
 obtain⟨_,_,D,_,hh,_⟩:=co hD
 set h:=w6 V
 have a3:be ((aD (K:=K))^[h] (a9 0 X)) (a9 0 dM):=by
  have hk:h=(h-1)+1:=by have:=D.Y;omega
  rw[hk];exact h0 (h-1)
 have hq:=oC _ _ _ (.symm _ _ a3) (dT hD X hX)
 exact w ((bl ((cv hq (2*((h:ℤ)-2))).some.trans (aN _ X).some).symm).mpr (hz0 _))
def dI(M N:aa K V):Prop:=Subsingleton (a6 M N)/\Subsingleton (b9 M N)
abbrev fO (K V:Type) [Field K][Quiver.{1} V]:=aa K V->Prop
def jh(U:fO K V)(N:aa K V):Prop:=∀ ⦃M⦄,U M->dI M N
def d6(U:fO K V)(M:aa K V):Prop:=ab M/\∀ ⦃N⦄,jh U N->dI M N
lemma bM{A B C:Type*}[y0 A][y0 B][y0 C][t4 K A][t4 K B][t4 K C]{f:A→ₗ[K]B}{g:B→ₗ[K]C}(hx:oK f g)(hA:Subsingleton A)(hC:Subsingleton C):Subsingleton B:=
 ⟨λx y=>nJ<|let⟨a,h⟩:=(hx (x-y)).mp (hC.elim _ 0)
  h▸hA.elim a 0▸t5 f⟩
lemma kU {A B C:aa K V} (f:a6 A B) (g:a6 B C)
  (hx:∀u,oK (f.p u) (g.p u)) (hA:ab A) (hC:ab C):ab B:=
 λu=>Module.finite_def.mpr
  (show(⊤: Submodule K (B.S u)).FG from Submodule.fg_of_fg_map_of_fg_inf_ker (g.p u)
   (by have:=hC u;exact IsNoetherian.noetherian _)
   (by
    rw[top_inf_eq,LinearMap.exact_iff.mp (hx u),<-Submodule.map_top]
    have:=hA u;exact(Module.Finite.fg_top (R:=K)).map (f.p u)))
lemma bT{M M' N N':aa K V}(e1:aX M M')(e2:aX N N')(h:dI M N):dI M' N':=⟨(aT e1 e2).toEquiv.subsingleton_congr.mp h.1,(bO e1 e2).toEquiv.subsingleton_congr.mp h.2⟩
lemma ej{M N:aa K V}(h:b4 M):dI M N:=⟨ee h,bA (λ_ _ φ=>⟨0,(ee h).elim _ φ⟩) _⟩
lemma ib{M N:aa K V}(h:b4 N):dI M N:=⟨⟨λ_ _=>a6.ext<|z1 λu=>nM λ_=>(h u).elim _ _⟩,⟨o0 λ_ _=>(nX _).mpr<|nw ⟨0,z1 λ_=>nM λ_=>(h _).elim _ _⟩⟩⟩
lemma cu{A B C:aa K V}(f:a6 A B)(g:a6 B C)(hx:∀u,oK (f.p u) (g.p u)):kt (fE f) (jT g):=
 ⟨λ_ _ _=>oq,(ce g).surj,λu y=>
  ⟨λh=>let⟨a,ha⟩:=(hx u y).mp (z5 Subtype.val h);⟨⟨y,a,ha⟩,rfl⟩,λ⟨⟨_,a,ha⟩,h⟩=>oq (h▸(hx u _).mpr ⟨a,ha⟩)⟩⟩
lemma lc {W1 W2 M W3 W4 N:aa K V}
  (f1:a6 W1 W2) (f2:a6 W2 M) (g1:a6 M W3) (g2:a6 W3 W4)
  (hx1:∀u,oK (f1.p u) (f2.p u))
  (e:∀u,oK (f2.p u) (g1.p u))
  (c:∀u,oK (g1.p u) (g2.p u))
  (h1:dI W1 N) (h2:dI W2 N) (h3:dI W3 N) (h4:dI W4 N):dI M N:=by
 have:=h1.1;have:=h2.1;have:=h3.2;have:=h4.2
 obtain⟨_,i1,_,_,j,_,_⟩:=ak (cu f1 f2 hx1) N
 obtain⟨_,_,_,k,_,_,s3⟩:=ak (cu g1 g2 c) N
 obtain⟨_,_,w,_,_,e2,_⟩:=ak (cu f2 g1 e) N
 exact⟨bM w (bM k h3.1 (ak (dx (fE g2)
   λ_ _ _=>oq) N).choose_spec.2.2.2.2.2.subsingleton) i1.subsingleton,bM e2 s3.subsingleton (bM j (ak (ce f1) N).choose_spec.1.subsingleton h2.2)⟩
lemma lb {M W1 W2 X W3 W4:aa K V}
  (f1:a6 W1 W2) (f2:a6 W2 X) (g1:a6 X W3) (g2:a6 W3 W4)
  (hx1:∀u,oK (f1.p u) (f2.p u))
  (e:∀u,oK (f2.p u) (g1.p u))
  (c:∀u,oK (g1.p u) (g2.p u))
  (h1:dI M W1) (h2:dI M W2) (h3:dI M W3) (h4:dI M W4):dI M X:=by
 have:=h1.2;have:=h2.2;have:=h3.1;have:=h4.1
 obtain⟨_,_,_,_,k,_,_,s1⟩:=bk M (cu f1 f2 hx1)
 obtain⟨_,_,i3,_,_,j,_,_⟩:=bk M (cu g1 g2 c)
 obtain⟨_,_,_,w,_,_,e2,_⟩:=bk M (cu f2 g1 e)
 exact⟨bM w (bM k h2.1 (bk M
   (ce f1)).choose_spec.2.2.2.2.2.2.subsingleton) i3.subsingleton,bM e2 s1.subsingleton (bM j (bk M (dx (fE g2) λ_ _ _=>oq)).choose_spec.2.1.subsingleton h3.2)⟩
lemma iD(A B:aa K V):kt (dO A B) (cw A B):=⟨λ_ _ _=>z5 Prod.fst,λ_ b=>⟨(0,b),rfl⟩,λ_ ⟨a,_⟩=>⟨λh=>⟨a,zP rfl h.symm⟩,λ⟨_,h⟩=>(z5 Prod.snd h).symm⟩⟩
lemma mE {P:aa K V->Prop} (hz:∀X,b4 X->P X)
  (hi:∀{X Y},aX X Y->P X->P Y) (hp:∀{X Y},P X->P Y->P (bo X Y))
  {ι:Type 1}[zI ι]{F:ι->aa K V} (hF:∀i,P (F i)):P (nm F):=by
 classical
 have hs (s:Finset ι):P (nm λx:{i // i∈s}=>F x.1):=by
  induction s using Finset.induction_on with
  | empty=>exact hz _ λ_=>⟨λ_ _=>z1 λx=>(Finset.notMem_empty _ x.2).elim⟩
  | @insert a s ha ih=>
   let eq (u):(F a).S u×(∀x:{i // i∈s},(F x.1).S u)≃
      ∀x:{i // i∈insert a s},(F x.1).S u:=
    ⟨λp x=>if h:x.1=a then Eq.rec (motive:=λk _=>(F k).S u) p.1 h.symm
       else p.2 ⟨x.1,(Finset.mem_insert.mp x.2).resolve_left h⟩,λg=>(g ⟨a,Finset.mem_insert_self a s⟩,λx=>g ⟨x.1,Finset.mem_insert_of_mem x.2⟩),λ_=>zP (s8 rfl) (z1 λ⟨i,m⟩=>s9 λe:i=a=>ha (e▸m)),λ_=>z1 λ⟨i,_⟩=>by
       by_cases h:i=a;· subst h;simp
       · simp[h]⟩
   have eqa {u} (p) (m:a∈insert a s):eq u p ⟨a,m⟩=p.1:=s8 rfl
   have eqn {u} (p) {i} (m:i∈insert a s) (h:i≠a):
      eq u p ⟨i,m⟩=p.2 ⟨i,(Finset.mem_insert.mp m).resolve_left h⟩:=s9 h
   exact hi (az (M:=bo (F a) (nm λx:{i // i∈s}=>F x.1))
    (N:=nm λx:{i // i∈insert a s}=>F x.1)
    ⟨λu=>⟨⟨eq u,λx y=>z1 λ⟨i,m⟩=>
        if h:i=a then by subst h;exact(eqa _ m).trans (z6 (· + ·) (eqa x m).symm (eqa y m).symm)
        else (eqn _ m h).trans (z6 (· + ·) (eqn x m h).symm (eqn y m h).symm)⟩,λc x=>z1 λ⟨i,m⟩=>
        if h:i=a then by subst h;exact(eqa _ m).trans (z5 (c • ·) (eqa x m).symm)
        else (eqn _ m h).trans (z5 (c • ·) (eqn x m h).symm)⟩,λe x=>z1 λ⟨i,m⟩=>
        if h:i=a then by subst h;exact(eqa _ m).trans (z5 ((F i).act e) (eqa x m).symm)
        else (eqn _ m h).trans (z5 ((F i).act e) (eqn x m h).symm)⟩ λu=>(eq u).bijective) (hp (hF a) ih)
 exact hi (az (M:=nm λx:{i // i∈(univ:Finset ι)}=>F x.1)
  (N:=nm F) ⟨λ_=>⟨⟨λf i=>f ⟨i,mem_univ i⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩ λ_=>
   ⟨λ_ _ h=>z1 λ⟨i,_⟩=>z9 h i,λg=>⟨λx=>g x.1,rfl⟩⟩)
  (hs univ)
lemma kR {A B:aa K V} (hA:ab A) (hB:ab B):ab (bo A B):=
 λu=>by have:=hA u;have:=hB u;change zF K (A.S u×B.S u);infer_instance
lemma dS{U:fO K V}{M:aa K V}(c:ab M)(h:U M):d6 U M:=⟨c,λ_ hN=>hN h⟩
lemma f3{U:fO K V}{M M':aa K V}(e:aX M M')(h:d6 U M):d6 U M':=⟨bm e h.1,λ_ hN=>bT e (.refl _) (h.2 hN)⟩
lemma iG{U:fO K V}{M:aa K V}(h:b4 M):d6 U M:=⟨λu=>d4 (h u),λ_ _=>ej h⟩
lemma lv{U:fO K V}{A B:aa K V}(hA:d6 U A)(hB:d6 U B):d6 U (bo A B):=
 ⟨kR hA.1 hB.1,λ_ hN=>let⟨_,_,h2,_,_,c,_⟩:=ak (iD A B) _
  ⟨bM h2 (hB.2 hN).1 (hA.2 hN).1,bM c (hB.2 hN).2 (hA.2 hN).2⟩⟩
lemma k8{U:fO K V}{W1 W2 M W3 W4:aa K V}(f1:a6 W1 W2)(f2:a6 W2 M)(g1:a6 M W3)(g2:a6 W3 W4)(e:∀u,oK (f1.p u) (f2.p u))(x2:∀u,oK (f2.p u) (g1.p u))(c:∀u,oK (g1.p u) (g2.p u))(h1:d6 U W1)(h2:d6 U W2)(h3:d6 U W3)(h4:d6 U W4):d6 U M:=⟨kU f2 g1 x2 h2.1 h3.1,λ_ hN=>lc f1 f2 g1 g2 e x2 c (h1.2 hN) (h2.2 hN) (h3.2 hN) (h4.2 hN)⟩
lemma jN{U:fO K V}{N:aa K V}(h:jh U N):jh (d6 U) N:=λ_ hM=>hM.2 h
lemma kY {U:fO K V}{A B C:ax K V}
  (φ:aq A B) (τ:aq B C)
  (hφ:∀n,d6 U (a5 (b8 φ) n)) (hτ:∀n,d6 U (a5 (b8 τ) n)) (n:ℤ):
  d6 U (a5 (b8 ⟨λm=>(τ.f m).comp (φ.f m),λm=>a6.ext<|z1 λu=>nM λx=>(z5 (λk:a6 _ _=>k.p u ((φ.f m).p u x)) (τ.C m)).trans (z5 ((τ.f (m-1)).p u) (z5 (λk:a6 _ _=>k.p u x) (φ.C m)))⟩)
    n):=by
 have cm {X Y:ax K V} (f:aq X Y) (m u x):
    (Y.d m).p u ((f.f m).p u x)=(f.f (m-1)).p u ((X.d m).p u x):=
  z5 (λk:a6 _ _=>k.p u x) (f.C m)
 let ψ:aq A C:=⟨λm=>(τ.f m).comp (φ.f m),λm=>a6.ext<|z1 λu=>nM λx=>(cm τ m u _).trans (z5 ((τ.f (m-1)).p u) (cm φ m u x))⟩
 let α:aq (b8 φ) (b8 ψ):=
  ⟨λm=>⟨λu=>((τ.f m).p u).prodMap .id,λe x=>zP ((τ.f m).C e x.1) rfl⟩,λm=>a6.ext<|z1 λu=>nM λx=>zP
     (by
         change (C.d m).p u ((τ.f m).p u x.1)+(τ.f (m-1)).p u ((φ.f (m-1)).p u x.2)=(τ.f (m-1)).p u ((B.d m).p u x.1+(φ.f (m-1)).p u x.2)
         rw[s5,cm τ]) rfl⟩
 let G:aq (b8 τ) (b8 α):=
  ⟨λm=>⟨λ_=>⟨⟨λp=>((p.1,0),(p.2,0)),λ_ _=>zP (zP rfl (t9 0).symm) (zP rfl (t9 0).symm)⟩,λ_ _=>zP (zP rfl (smul_zero _).symm) (zP rfl (smul_zero _).symm)⟩,λe _=>zP (zP rfl ((A.o (m-1)).act e).map_zero.symm) (zP rfl ((A.o (m-1-1)).act e).map_zero.symm)⟩,λm=>a6.ext<|z1 λu=>nM λp=>zP
     (zP
       (by
            change ((C.d m).p u p.1+(τ.f (m-1)).p u ((φ.f (m-1)).p u 0)) +
            (τ.f (m-1)).p u p.2=(C.d m).p u p.1+(τ.f (m-1)).p u p.2;simp)
       (by change -(A.d (m-1)).p u 0+0=0;simp))
     (zP
       (by
            change -((B.d (m-1)).p u p.2+(φ.f (m-1-1)).p u 0)=
            -(B.d (m-1)).p u p.2;simp)
       (by change -(-(A.d (m-1-1)).p u 0)=0;simp))⟩
 have cC {X Y:ax K V} (f:aq X Y) {p q:ℤ} (e:p=q) (u)
    (z:((b8 f).o p).S u):
    (a4 (F:=(b8 f).o) e).p u z=
      ((a4 (F:=Y.o) e).p u z.1,(a4 (F:=X.o) (z5 (· - 1) e)).p u z.2):=by cases e;rfl
 have cS {X:ax K V}{p q:ℤ} (e:p=q) (u) (z:(X.o p).S u):
    (a4 (F:=X.o) e.symm).p u ((a4 (F:=X.o) e).p u z)=z:=by
  cases e;rfl
 have cD {X:ax K V}{p q:ℤ} (e:p=q) (u) (z:(X.o p).S u):
    (a4 (F:=X.o) (z5 (· - 1) e)).p u ((X.d p).p u z)=
      (X.d q).p u ((a4 (F:=X.o) e).p u z):=by cases e;rfl
 have cF {X Y:ax K V} (f:aq X Y) {p q:ℤ} (e:p=q) (u) (z:(X.o p).S u):
    (a4 (F:=Y.o) e).p u ((f.f p).p u z)=
      (f.f q).p u ((a4 (F:=X.o) e).p u z):=by cases e;rfl
 have hα (m):d6 U (a5 (b8 α) m):=f3 (az (an G m) λu=>
  let e1:=ov m 1
  let e2:m+1-1-1=m-1:=z5 (· - 1) e1
  ⟨λx y h=>nJ<|by
    have h0:(an G m).p u (x-y)=0:=by rw[r4,h,sub_self]
    obtain⟨⟨⟨c,b⟩,_⟩,e⟩:=oB _ (x-y);rw[<-e] at h0 ⊢
    obtain⟨⟨⟨c',a'⟩,⟨b',a''⟩⟩,hw⟩:=nv ((nW _).mp h0)
    have h1:(a4 (F:=(b8 α).o) e1).p u
        (((b8 α).d (m+1)).p u ((c',a'),(b',a'')))=((c,0),(b,0)):=
      z5 Subtype.val hw
    rw[cC α e1,cC ψ e1,cC φ e2] at h1
    have aM:(a4 e1).p u (((C.d (m+1)).p u c' +
        (τ.f _).p u ((φ.f _).p u a'))+(τ.f _).p u b')=c:=z5 (·.1.1) h1
    have w:(a4 e2).p u (-(A.d _).p u a'+a'')=0:=z5 (·.1.2) h1
    have aL:(a4 e2).p u (-((B.d _).p u b'+(φ.f _).p u a''))=b:=
      z5 (·.2.1) h1
    have a0:(a4 e2).p u a''=(a4 e2).p u ((A.d _).p u a'):=by rw[s5,r3,add_comm,<-pd] at w;exact eq_of_sub_eq_zero w
    refine(nW _).mpr<|nw
      ⟨(c',b'+(φ.f (m+1-1)).p u a'),oq ?_⟩
    change (a4 (F:=(b8 τ).o) e1).p u
      ((C.d (m+1)).p u c'+(τ.f _).p u (b'+(φ.f _).p u a'), -(B.d _).p u (b'+(φ.f _).p u a'))=(c,b)
    exact(cC τ e1 u _).trans<|zP
      (by dsimp only;rw[<-aM];exact z5 ((a4 e1).p u) (by rw[map_add];abel))
      (by
           dsimp only;rw[<-aL,map_add,cm φ,map_neg,map_add,map_neg,map_add,cF φ e2,cF φ e2,a0]),λz=>by
    obtain⟨⟨⟨⟨c,a⟩,⟨b,a'⟩⟩,hz⟩,rfl⟩:=oB _ z
    have ad:((C.d m).p u c+(τ.f (m-1)).p u ((φ.f (m-1)).p u a)) +
        (τ.f (m-1)).p u b=0:=z5 (·.1.1) hz
    have a3: -(A.d (m-1)).p u a+a'=0:=z5 (·.1.2) hz
    have z21: -((B.d (m-1)).p u b+(φ.f (m-1-1)).p u a')=0:=z5 (·.2.1) hz
    have ha:a'=(A.d (m-1)).p u a:=eq_of_sub_eq_zero (by rwa [add_comm,<-pd] at a3)
    refine⟨Submodule.Quotient.mk ⟨(c,b+(φ.f (m-1)).p u a),zP
        (by
           change (C.d m).p u c+(τ.f (m-1)).p u (b+(φ.f (m-1)).p u a)=0
           rw[s5,<-ad];abel)
        (by
           change -(B.d (m-1)).p u (b+(φ.f (m-1)).p u a)=0
           rwa [s5,cm φ,<-ha])⟩,(nX _).mpr<|nw ⟨((0,0),(0,(a4 (F:=A.o) e2.symm).p u (-a))),oq ?_⟩⟩
    change (a4 (F:=(b8 α).o) e1).p u
      ((((C.d (m+1)).p u 0+(τ.f _).p u ((φ.f _).p u 0))+(τ.f _).p u 0,-(A.d _).p u 0+(a4 e2.symm).p u (-a)),(-((B.d _).p u 0+(φ.f _).p u ((a4 e2.symm).p u (-a))), -(-(A.d _).p u ((a4 e2.symm).p u (-a)))))=
      ((c-c,0-a),(b+(φ.f (m-1)).p u a-b,0-a'))
    refine(cC α e1 u _).trans<|zP
      ((cC ψ e1 u _).trans (zP (by dsimp only;simp) ?_))
      ((cC φ e2 u _).trans (zP ?_ ?_))
    · simp only[t5,neg_zero,t8,zero_sub];exact cS e2.symm u (-a)
    · simp only[t5,t8,r3,add_sub_cancel_left];rw[cF φ e2,cS e2.symm,neg_neg]
    · simp only[neg_neg,zero_sub,ha]
      exact(cD e2 u _).trans ((z5 _ (cS e2.symm u (-a))).trans (r3 _ a))⟩) (hτ m)
 obtain⟨ι,π,h1,h2,_⟩:=cJ α n;obtain⟨_,j,_,_,h3⟩:=cJ α (n+1)
 exact k8 ((a4 (F:=a5 (b8 φ)) (ov n 1)).comp j)
  (an α n) ι π (λu=>(by
    rintro _ rfl q hx;exact hx u:
    ∀k (e:k=n) (q:a6 _ (a5 (b8 φ) k)),(∀u,oK (q.p u) ((an α k).p u))->
      oK (((a4 e).comp q).p u) _) _ _ j h3)
  h1 h2 (hα (n+1)) (hφ n) (hα n) (hφ (n-1))
def kf {C D:ac K V} (φ:bc C D):ac K V where
 o n:=k4 (D.o n) (C.o (n-1))
 d n:=⟨λu v=>⟨⟨λx=>((D.d n).p u v x.1+(φ.f (n-1)).p u v x.2,-(C.d (n-1)).p u v x.2),λa b=>zP
    (by
      change (D.d n).p u v (a.1+b.1)+(φ.f (n-1)).p u v (a.2+b.2)=
       ((D.d n).p u v a.1+(φ.f (n-1)).p u v a.2) +
        ((D.d n).p u v b.1+(φ.f (n-1)).p u v b.2)
      rw[s5,s5];abel)
    (by
      change -(C.d (n-1)).p u v (a.2+b.2)=
       -(C.d (n-1)).p u v a.2 + -(C.d (n-1)).p u v b.2
      rw[s5,neg_add])⟩,λc a=>zP
    (by
      change (D.d n).p u v (c•a.1)+(φ.f (n-1)).p u v (c•a.2)=
       c•((D.d n).p u v a.1+(φ.f (n-1)).p u v a.2)
      rw[s7,s7,smul_add])
    (by
      change -(C.d (n-1)).p u v (c•a.2)=c•-(C.d (n-1)).p u v a.2
      rw[s7,smul_neg])⟩,λe v a=>zP
   (by
     change (D.d n).p _ v ((D.o n).L e v a.1) +
      (φ.f (n-1)).p _ v ((C.o (n-1)).L e v a.2)=
      (D.o (n-1)).L e v ((D.d n).p _ v a.1+(φ.f (n-1)).p _ v a.2)
     rw[s5,(D.d n).J,(φ.f (n-1)).J])
   (by
     change -(C.d (n-1)).p _ v ((C.o (n-1)).L e v a.2)=
      (C.o (n-1-1)).L e v (-(C.d (n-1)).p _ v a.2)
     rw[r3,(C.d (n-1)).J]),λe u a=>zP
   (by
     change (D.d n).p u _ ((D.o n).R e u a.1) +
      (φ.f (n-1)).p u _ ((C.o (n-1)).R e u a.2)=
      (D.o (n-1)).R e u ((D.d n).p u _ a.1+(φ.f (n-1)).p u _ a.2)
     rw[s5,(D.d n).G,(φ.f (n-1)).G])
   (by
     change -(C.d (n-1)).p u _ ((C.o (n-1)).R e u a.2)=
      (C.o (n-1-1)).R e u (-(C.d (n-1)).p u _ a.2)
     rw[r3,(C.d (n-1)).G])⟩
 dd n:=Hom.ext λu v ⟨x,y⟩=>zP
  (by
    have hd:(D.d (n-1)).p u v ((D.d n).p u v x)=0:=
     z5 (λk:Hom _ _=>k.p u v x) (D.dd n)
    have hc:(D.d (n-1)).p u v ((φ.f (n-1)).p u v y)=
      (φ.f (n-1-1)).p u v ((C.d (n-1)).p u v y):=
     z5 (λk:Hom _ _=>k.p u v y) (φ.C (n-1))
    change (D.d (n-1)).p u v ((D.d n).p u v x+(φ.f (n-1)).p u v y) +
     (φ.f (n-1-1)).p u v (-(C.d (n-1)).p u v y)=0
    rw[s5,hd,t8,r3,hc,oy])
  (by
    have hc:(C.d (n-1-1)).p u v ((C.d (n-1)).p u v y)=0:=
     z5 (λk:Hom _ _=>k.p u v y) (C.dd (n-1))
    change -(C.d (n-1-1)).p u v (-(C.d (n-1)).p u v y)=0
    rw[r3,neg_neg,hc])
def dz[zI V][zA V][zB V]{C D:ac K V}(φ:bc C D):bc (aR C) (aR D):=
 ⟨λn=>⟨λu v=>((cU (φ.f n)).p u v).prodMap ((el (φ.f (n-1))).p u v),λa v x=>zP ((cU _).J a v x.1) ((el _).J a v x.2),λa u x=>zP ((cU _).G a u x.1) ((el _).G a u x.2)⟩,λn=>Hom.ext λu v ⟨x,y⟩=>zP
   (by
     change (cU (D.d n)).p u v ((cU (φ.f n)).p u v x) +
       (bq (D.o (n-1))).p u v ((el (φ.f (n-1))).p u v y)=
       (cU (φ.f (n-1))).p u v ((cU (C.d n)).p u v x+(bq (C.o (n-1))).p u v y)
     rw[s5]
     exact z6 (· + ·)
      (z2 λ_ q=>z5 (λk:Hom _ _=>k.p u _ (x _ q)) (φ.C n))
      (z5 (λk:Hom _ _=>k.p u v y) (dn (φ.f (n-1)))).symm)
   (z2 λa q=>by
    change 0 + -(D.d (n-1)).p u a.1 ((φ.f (n-1)).p u a.1 (y a q))=(φ.f (n-1-1)).p u a.1 (0 + -(C.d (n-1)).p u a.1 (y a q))
    rw[t8,t8,r3]
    exact z5 Neg.neg
     (z5 (λk:Hom _ _=>k.p u a.1 (y a q)) (φ.C (n-1))))⟩
def mT[zI V][zA V][zB V]{C D:ac K V}(φ:bc C D):bc (aj C) (aj D):=
 ⟨λn=>⟨λu v=>((bX (φ.f n)).p u v).prodMap ((d8 (φ.f (n-1))).p u v),λa v x=>zP ((bX _).J a v x.1) ((d8 _).J a v x.2),λa u x=>zP ((bX _).G a u x.1) ((d8 _).G a u x.2)⟩,λn=>Hom.ext λu v ⟨x,y⟩=>zP
   (by
     change (bX (D.d n)).p u v ((bX (φ.f n)).p u v x) +
       (cj (D.o (n-1))).p u v ((d8 (φ.f (n-1))).p u v y)=
       (bX (φ.f (n-1))).p u v ((bX (C.d n)).p u v x+(cj (C.o (n-1))).p u v y)
     rw[s5]
     exact z6 (· + ·)
      (z2 λ_ p=>z5 (λk:Hom _ _=>k.p _ v (x _ p)) (φ.C n))
      (z5 (λk:Hom _ _=>k.p u v y) (cV (φ.f (n-1)))).symm)
   (z2 λa p=>by
    change 0 + -(D.d (n-1)).p a.2.1 v ((φ.f (n-1)).p a.2.1 v (y a p))=(φ.f (n-1-1)).p a.2.1 v (0 + -(C.d (n-1)).p a.2.1 v (y a p))
    rw[t8,t8,r3]
    exact z5 Neg.neg
     (z5 (λk:Hom _ _=>k.p a.2.1 v (y a p)) (φ.C (n-1))))⟩
def ip[zI V][zA V][zB V]{C D:ac K V}(φ:bc C D):bc (aD C) (aD D):=mT (dz φ)
def ic{ι:Type 1}(F:ι->ax K V):ax K V:=
 ⟨λn=>nm λi=>(F i).o n,λn=>⟨λu=>⟨⟨λf i=>((F i).d n).p u (f i),λ_ _=>z1 λ_=>s5 ..⟩,λ_ _=>z1 λ_=>s7 ..⟩,λe f=>z1 λi=>((F i).d n).C e (f i)⟩,λn=>a6.ext<|z1 λu=>nM λf=>z1 λi=>z5 (λk:a6 _ _=>k.p u (f i)) ((F i).dd n)⟩
def gx {ι:Type 1} (F:ι->ax K V) (n:ℤ):
  aX (a5 (ic F) n) (nm λi=>a5 (F i) n):=by
 have hc {a b:ℤ} (h:a=b) (u) (f:((ic F).o a).S u) (i):
   (a4 (F:=(ic F).o) h).p u f i=(a4 (F:=(F i).o) h).p u (f i):=
  by cases h;rfl
 exact az ⟨λu=>liftQ _
  ⟨⟨λx i=>Submodule.Quotient.mk ⟨x.1 i,z9 x.2 i⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩
  (λ_ hm=>by
   obtain⟨z,hz⟩:=nv hm
   exact z1 λi=>(nW _).mpr<|nw
    ⟨z i,oq ((hc _ u _ i).symm.trans (z9 (z5 Subtype.val hz) i))⟩),λ_=>nZ λ_=>rfl⟩
  λu=>⟨o0 λ_ _ h=>by
    choose y hy using λi=>nv ((nX _).mp (z9 h i))
    exact(nX _).mpr<|nw
     ⟨y,oq<|z1 λi=>(hc _ u _ i).trans (z5 Subtype.val (hy i))⟩,λg=>by
    choose x hx using λi=>oB _ (g i)
    exact⟨Submodule.Quotient.mk ⟨λi=>(x i).1,z1 λi=>(x i).2⟩,funext hx⟩⟩
lemma g7 [zI V][zA V]
  [zB V]{P:aa K V->Prop}
  (hz:∀X,b4 X->P X) (hi:∀{X Y},aX X Y->P X->P Y)
  (hp:∀{X Y},P X->P Y->P (bo X Y))
  (hx5:∀{W1 W2 M W3 W4}(f1:a6 W1 W2) (f2:a6 W2 M) (g1:a6 M W3) (g2:a6 W3 W4),(∀u,oK (f1.p u) (f2.p u))->(∀u,oK (f2.p u) (g1.p u))->
    (∀u,oK (g1.p u) (g2.p u))->P W1->P W2->P W3->P W4->P M)
  (C:ac K V) (hC:∀w m,P (a5 (aH w C) m)) (v:V) (n:ℤ):
  P (a5 (aH v (aR C)) n):=by
 let ψ:aq (ic λj: Σ a:oX V,zR v a.2.1=>aH j.1.1 C)
    (ic λi: Σ W6,zR v W6=>aH i.1 C):=
  ⟨λm=>⟨λu=>⟨⟨λg i=>(bq (C.o m)).p u v (λa q=>g ⟨a,q⟩) i.1 i.2,λx y=>z1 λi=>z9 (z9 (((bq (C.o m)).p u v).map_add (λa q=>x ⟨a,q⟩) (λa q=>y ⟨a,q⟩)) i.1) i.2⟩,λc x=>z1 λi=>z9 (z9 (((bq (C.o m)).p u v).map_smul c (λa q=>x ⟨a,q⟩)) i.1) i.2⟩,λe x=>z1 λi=>z9 (z9 ((bq (C.o m)).J e v (λa q=>x ⟨a,q⟩)) i.1) i.2⟩,λm=>a6.ext<|z1 λu=>nM λg=>z1 λi=>z9 (z9 (z5 (λk:Hom _ _=>k.p u v λa q=>g ⟨a,q⟩) (dn (C.d m))) i.1) i.2⟩
 have h0 (m):=hi (gx _ m).symm (mE hz hi hp λi: Σ W6,zR v W6=>hC i.1 m)
 have h1 (m):=hi (gx _ m).symm (mE hz hi hp λj: Σ a:oX V,zR v a.2.1=>hC j.1.1 m)
 obtain⟨ι,π,x1,x2,x3⟩:=cJ ψ n
 exact hi (cy (C:=b8 ψ) (D:=aH v (aR C))
  ⟨λ_=>⟨λ_=>⟨⟨λp=>(λw q=>p.1 ⟨w,q⟩,λa q=>p.2 ⟨a,q⟩),λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_=>a6.ext<|z1 λ_=>nM λ_=>zP rfl (z2 λ_ _=>t8 _)⟩
  ⟨λ_=>⟨λ_=>⟨⟨λp=>(λi=>p.1 i.1 i.2,λj=>p.2 j.1 j.2),λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_=>a6.ext<|z1 λ_=>nM λ_=>zP rfl (z1 λ_=>(t8 _).symm)⟩
  (λ_ _ _=>rfl) (λ_ _ _=>rfl) n)
  (hx5 _ ι π _ x1 x2 x3 (h1 n) (h0 n) (h1 (n-1)) (h0 (n-1)))
lemma gW[zI V][zA V][zB V]{U:fO K V}(E:ac K V)(b:ℤ){X:QB K V}(hEb:d0 (ap E b) X)(hEne:∀n,n≠b->ay (ap E n))(hF:∀u v,zF K (X.S u v))(hp:∀v,jh U (cA v X))(w:V)(n:ℤ):ab (a5 (aH w (aR E)) n)/\jh U (a5 (aH w (aR E)) n):=
 g7 (P:=λM=>ab M/\jh U M) (λ_ hz=>⟨λu=>d4 (hz u),λ_ _=>ib hz⟩)
  (λe h=>⟨bm e h.1,λ_ hM=>bT (.refl _) e (h.2 hM)⟩)
  (λhA hB=>⟨kR hA.1 hB.1,λ_ hM=>
   let⟨_,_,_,h2,_,_,h5,_⟩:=bk _ (iD _ _)
   ⟨bM h2 (hA.2 hM).1 (hB.2 hM).1,bM h5 (hA.2 hM).2 (hB.2 hM).2⟩⟩)
  (λf1 c g1 g2 k x2 j h1 h2 h3 h4=>⟨kU c g1 x2 h2.1 h3.1,λ_ hM=>lb f1 c g1 g2 k x2 j (h1.2 hM) (h2.2 hM) (h3.2 hM) (h4.2 hM)⟩)
  E (λv m=>if hm:m=b then by
   subst hm;let e:=((b6 v E m).trans (fj v hEb)).symm
   exact⟨bm e λu=>hF u v,λ_ hM=>bT (.refl _) e (hp v hM)⟩
  else let hz:=bg (b6 v E m).symm λr=>hEne m hm r v
   ⟨λu=>d4 (hz u),λ_ _=>ib hz⟩) w n
lemma gX [zI V][zA V]
  [zB V]{U:fO K V}{C D:ac K V} (φ:bc C D)
  (hφ:∀v n,d6 U (a5 (b8 (aJ v φ)) n)) (v:V) (n:ℤ):
  d6 U (a5 (b8 (aJ v (dz φ))) n):=by
 let α:aq (aH v (aR (kf φ))) (b8 (aJ v (dz φ))):=
  ⟨λ_=>⟨λ_=>⟨⟨λp=>((λw q=>(p.1 w q).1,λa q=>(p.2 a q).1),(λw q=>(p.1 w q).2,λa q=>-(p.2 a q).2)),λ_ _=>zP rfl (zP rfl (z2 λ_ _=>neg_add _ _))⟩,λ_ _=>zP rfl (zP rfl (z2 λ_ _=>(smul_neg _ _).symm))⟩,λ_ _=>zP rfl (zP rfl (z2 λ_ _=>(r3 _ _).symm))⟩,λm=>a6.ext<|z1 λu=>nM λp=>zP
      (zP (z2 λw q=>by
        change ((D.d m).p u w (p.1 w q).1 +
           (bq (D.o (m-1))).p u v (λa r=>(p.2 a r).1) w q) +
           (φ.f (m-1)).p u w (p.1 w q).2=
          ((D.d m).p u w (p.1 w q).1+(φ.f (m-1)).p u w (p.1 w q).2) +((bq ((kf φ).o (m-1))).p u v p.2 w q).1
        have a0:((bq ((kf φ).o (m-1))).p u v p.2 w q).1=
           (bq (D.o (m-1))).p u v (λa r=>(p.2 a r).1) w q:=
          let af:=AddMonoidHom.fst ((D.o (m-1)).S u w) ((C.o (m-1-1)).S u w)
          (af.map_sub _ _).trans<|z6 (· - ·)
           ((s6 af _ _).trans (zC λ_ _=>s6 af _ _))
           ((s6 af _ _).trans (zC λ_ _=>s6 af _ _))
        rw[a0];abel)
        (z2 λa q=>by
          change (0 + -(D.d (m-1)).p u a.1 (p.2 a q).1) +
            (φ.f (m-1-1)).p u a.1 (-(p.2 a q).2)=
           0 + -((D.d (m-1)).p u a.1 (p.2 a q).1 +(φ.f (m-1-1)).p u a.1 (p.2 a q).2)
          rw[t8,t8,r3,neg_add]))
      (zP (z2 λw q=>by
        have hn:(bq (C.o (m-1-1))).p u v (λa r=>-(p.2 a r).2)=
           -(bq (C.o (m-1-1))).p u v (λa r=>(p.2 a r).2):=
          ((bq (C.o (m-1-1))).p u v).map_neg (λa r=>(p.2 a r).2)
        change -((C.d (m-1)).p u w (p.1 w q).2 +
           (bq (C.o (m-1-1))).p u v (λa r=>-(p.2 a r).2) w q)=
          -(C.d (m-1)).p u w (p.1 w q).2 +((bq ((kf φ).o (m-1))).p u v p.2 w q).2
        have j:((bq ((kf φ).o (m-1))).p u v p.2 w q).2=
           (bq (C.o (m-1-1))).p u v (λa r=>(p.2 a r).2) w q:=
          let as:=AddMonoidHom.snd ((D.o (m-1)).S u w) ((C.o (m-1-1)).S u w)
          (as.map_sub _ _).trans<|z6 (· - ·)
           ((s6 as _ _).trans (zC λ_ _=>s6 as _ _))
           ((s6 as _ _).trans (zC λ_ _=>s6 as _ _))
        have a3:(bq (C.o (m-1-1))).p u v (λa r=>-(p.2 a r).2) w q=
           -((bq (C.o (m-1-1))).p u v (λa r=>(p.2 a r).2) w q):=
          z9 (z9 hn w) q
        rw[a3,j];abel)
        (z2 λa q=>by
          change -(0 + -(C.d (m-1-1)).p u a.1 (-(p.2 a q).2))= -(0 + -(-(C.d (m-1-1)).p u a.1 (p.2 a q).2))
          rw[r3]))⟩
 let g {m u} (p:((b8 (aJ v (dz φ))).o m).S u):
    ((aH v (aR (kf φ))).o m).S u:=
  (λw q=>(p.1.1 w q,p.2.1 w q),λa q=>(p.1.2 a q,-p.2.2 a q))
 have hga {m u} (p):(α.f m).p u (g (m:=m) (u:=u) p)=p:=
  zP rfl (zP rfl (z2 λ_ _=>neg_neg _))
 have hag {m u} (x):g ((α.f m).p u x)=x:=
  zP (z2 λ_ _=>zP rfl rfl) (z2 λ_ _=>zP rfl (neg_neg _))
 exact f3 (cy α
  ⟨λm=>⟨λ_=>⟨⟨g,λ_ _=>zP (z2 λ_ _=>rfl)
      (z2 λ_ _=>zP rfl (neg_add _ _))⟩,λc p=>zP (z2 λ_ _=>rfl) (z2 λa q=>zP rfl (smul_neg c (p.2.2 a q)).symm)⟩,λe _=>zP (z2 λ_ _=>rfl) (z2 λa _=>zP rfl (((C.o (m-1-1)).L e a.1).map_neg _).symm)⟩,λm=>a6.ext<|z1 λu=>nM λp=>
     have hc:(((b8 (aJ v (dz φ))).d m).p u ((α.f m).p u (g p)))=
         (α.f (m-1)).p u (((aH v (aR (kf φ))).d m).p u (g p)):=
       z5 (λk:a6 _ _=>k.p u (g p)) (α.C m)
     (hag _).symm.trans ((z5 g hc.symm).trans (z5 (λz=>g (((b8 (aJ v (dz φ))).d m).p u z)) (hga p)))⟩
  (λ_ _=>hag) (λ_ _=>hga) n)
  (g7 (λ_=>iG) f3 lv k8 (kf φ) hφ v n)
def j8[zI V][zA V](U:fO K V)(Z:aa K V):Prop:=∃M,U M/\ab M/\(Z=gk M\/Z=aW M)
lemma kH[zI V][zA V][zB V]{U:fO K V}{Z:aa K V}(c:j8 U Z):ab Z:=by rcases c with ⟨_,_,hF,rfl | rfl⟩ <;> [exact cI hF;exact aQ hF]
def dX[zI V][zA V](U:fO K V):fO K V:=d6 (j8 U)
lemma ig[zI V][zA V][zB V]{U:fO K V}{C D:ax K V}(φ:aq C D)(hF:∀m,ab (a5 (b8 φ) m))(hφ:∀m,U (a5 (b8 φ) m))(n:ℤ):dX U (a5 (b8 (dQ φ)) n):=f3 ((bV (b8 φ) n (hF n)).some.symm.trans (kn φ n)) (lv (dS (cI (hF n)) ⟨_,hφ n,hF n,.inl rfl⟩) (dS (aQ (hF (n-1))) ⟨_,hφ (n-1),hF (n-1),.inr rfl⟩))
lemma g9[zI V][zA V][zB V]{D:ax K V}(hD:∀n,ab (a5 D n))(n:ℤ):ab (a5 (au D) n):=bm (bV D n (hD n)).some.symm (kR (cI (hD n)) (aQ (hD (n-1))))
lemma gH[zI V][zA V][zB V]{U:fO K V}{D:ax K V}(hfin:∀n,ab (a5 D n))(hp:∀n,jh U (a5 D n))(n:ℤ):jh (dX U) (a5 (au D) n):=
  jN λ_ ⟨M,hM,hFM,hZ⟩=>by
 have fS (m:ℤ):ab (a5 (ba 0 M) m):=
  if hm:m=0 then by subst hm;exact bm (cp 0 M).symm hFM
  else λu=>d4 (dv 0 m hm M u)
 have hd (s:ℤ):fQ (au (ba 0 M)) (dj s (au D)):=λm=>by
  have h1:=(fF fS (λm=>bm (bj s D m).symm
   (hfin (m-s)))).mpr (λm=>if hm:m=0 then by
    subst hm
    exact⟨(bT (cp 0 M).symm (bj s D 0).symm (hp _ hM)).1,(bT (cp 0 M).symm (bj s D 1).symm (hp _ hM)).2⟩
   else ⟨(ej (dv 0 m hm M)).1,(ej (dv 0 m hm M)).2⟩) m
  exact⟨(aT (.refl _) (dF s D m).some).toEquiv.subsingleton_congr.mp h1.1,(bO (.refl _) (dF s D (m+1)).some).toEquiv.subsingleton_congr.mp h1.2⟩
 have hsp (k:ℤ):dI (gk (a5 (ba 0 M) k)) (a5 (au D) n)/\
   dI (aW (a5 (ba 0 M) (k-1))) (a5 (au D) n):=by
  have e0:aX (a5 (dj (k-n) (au D)) k) (a5 (au D) n):=
   (bj (k-n) _ k).trans (by rw[sub_sub_cancel];exact .refl _)
  have e1:aX (a5 (dj (k+1-n) (au D)) (k+1)) (a5 (au D) n):=
   (bj (k+1-n) _ (k+1)).trans (by rw[sub_sub_cancel];exact .refl _)
  have hp0:dI (bo (gk (a5 (ba 0 M) k))
    (aW (a5 (ba 0 M) (k-1)))) (a5 (au D) n):=
   bT (bV (ba 0 M) k (fS k)).some (.refl _) ⟨(aT (.refl _) e0).toEquiv.subsingleton_congr.mp (hd (k-n) k).1,(bO (.refl _) e1).toEquiv.subsingleton_congr.mp (hd (k+1-n) k).2⟩
  have hp1:=bT (M':=bo (aW (a5 (ba 0 M) (k-1)))
   (gk (a5 (ba 0 M) k)))
   (az ⟨λ_=>⟨⟨Prod.swap,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩ λ_=>⟨λ_ _=>Prod.swap_inj.mp,λa=>⟨a.swap,a.swap_swap⟩⟩) (.refl _) hp0
  have:=hp0.1;have:=hp0.2;have:=hp1.1;have:=hp1.2
  obtain⟨_,i1,_,_,_,_,s1⟩:=ak (iD _ _) (a5 (au D) n)
  obtain⟨_,i2,_,_,_,_,s2⟩:=ak (iD _ _) (a5 (au D) n)
  exact⟨⟨i2.subsingleton,s1.subsingleton⟩,⟨i1.subsingleton,s2.subsingleton⟩⟩
 rcases hZ with rfl | rfl
 · exact bT (mv (cp 0 M)) (.refl _) (hsp 0).1
 · exact bT (iy (cp 0 M)) (.refl _) (hsp 1).2
lemma fZ[zI V][zA V][zB V](r:ℕ)(U:fO K V){D:ax K V}(c:∀n,ab (a5 D n))(hp:∀n,jh U (a5 D n)):(∀n,ab (a5 ((au (K:=
  K))^[r] D) n))/\
   ∀n,jh (dX^[r] U) (a5 ((au (K:=K))^[r] D) n):=by
 induction r with
 | zero=>exact⟨c,hp⟩
 | succ r ih=>
    simp only[y9]
    exact⟨g9 ih.1,gH ih.1 ih.2⟩
lemma lg[zB V]{U:fO K V}(b:ℤ){Z D:V->ax K V}(φ:∀v,aq (Z v) (D v))(hZb:∀v,zN (aX (a5 (Z v) b) (aB v)))(hZne:∀v n,n≠b->b4 (a5 (Z v) n))(hcone:∀v n,d6 U (a5 (b8 (φ v)) n))(hDp:∀v n,jh (d6 U) (a5 (D v) n))(v w:V)(s:ℤ)(hs:s≠0):fQ (D v) (dj s (D w)):=by
 have hPr (v N):Subsingleton (b9 (a5 (Z v) b) N):=
  (bO (hZb v).some (.refl N)).toEquiv.subsingleton_congr.mpr (bA (gq v) N)
 have hvan (v n) (hn:n≠b):b4 (a5 (D v) n):=by
  obtain⟨ι,π,x1,x2,_⟩:=cJ (φ v) n;have hpN:=hDp v n (hcone v n);have:=hpN.1
  have _:Subsingleton (b9 (a5 (Z v) (n-1)) (a5 (D v) n)):=
   if h1:n-1=b then h1▸hPr v _ else (ej (hZne v _ h1)).2
  have hss:Subsingleton (a6 (a5 (D v) n) (a5 (D v) n)):=
   bM (ak ⟨λu x y h=>nJ<|by
       obtain⟨z,hz⟩:=(x1 u (x-y)).mp (by rw[r4,h,sub_self])
       rw[<-hz,(hZne v n hn u).elim z 0,t5],(ce π).surj,λu y=>⟨λh=>(x2 u y).mp (z5 Subtype.val h),λ⟨x,h⟩=>oq (h▸(x2 u _).mpr ⟨x,rfl⟩)⟩⟩ _).choose_spec.2.2.1 hpN.1
     (ak (dx (fE π) λ_ _ _=>oq) _).choose_spec.2.2.2.2.2.subsingleton
  exact λu=>⟨λx y=>nJ<|z5 (λk:a6 _ _=>k.p u (x-y)) (hss.elim (.id _) 0)⟩
 have a3:Subsingleton (b9 (a5 (D v) b) (a5 (D w) b)):=by
  let N:=a5 (D w) b;let f0:=an (φ v) b
  obtain⟨_,j,_,aL,ad⟩:=cJ (φ v) (b+1);obtain⟨a0,_,aM,_,_⟩:=cJ (φ v) b;have he:=ov b 1
  have hK:=(bT (az (jT j) λu=>⟨λx y h=>nJ<|by
     obtain⟨z,hz⟩:=(aL u (x-y)).mp (by have h':j.p u x=j.p u y:=z5 Subtype.val h;rw[r4,h',sub_self])
     rw[<-hz,(hvan v (b+1) (by omega) u).elim z 0,t5],(ce j).surj u⟩) (.refl N) (hDp w b (hcone v (b+1)))).1
  have b0:kt ((a4 (F:=a5 (Z v)) he).comp (fE j)) (jT f0):=
   ⟨λu x y h=>oq ((by
    rintro _ rfl a c g;exact g:
       ∀k (e:k=b) (a c:(a5 (Z v) k).S u),(a4 (F:=a5 (Z v)) e).p u a=(a4 e).p u c->a=c) _ he x.1 y.1 h),(ce f0).surj,(by
      rintro _ rfl q hx u x;exact
      ⟨λh=>let⟨y,hy⟩:=(hx u x).mp (z5 Subtype.val h);⟨⟨x,y,hy⟩,rfl⟩,λ⟨⟨_,y,hy⟩,h⟩=>oq (h▸(hx u _).mpr ⟨y,hy⟩)⟩:
      ∀k (e:k=b) (q:a6 _ (a5 (Z v) k)),(∀u,oK (q.p u) ((an (φ v) k).p u))->∀u,oK (((a4 e).comp (fE q)).p u) ((jT f0).p u)) _ he j ad⟩
  have:=(hDp w b (hcone v b)).2
  exact bM (ak (cu f0 a0 aM) N).choose_spec.2.2.2.2.1
   (ak (dx (fE a0) λ_ _ _=>oq) N).choose_spec.2.2.2.2.2.subsingleton
   (bM (ak b0 N).choose_spec.2.2.2.1 hK (hPr v N))
 have zs (k) (hk:k-s≠b):dI (a5 (D v) b) (a5 (dj s (D w)) k):=
  ib (bg (bj s (D w) k).symm (hvan w _ hk))
 exact λm=>if hm:m=b then by
  subst hm
  exact⟨(zs m (by omega)).1,if h1:m+1-s=m then
   (bO (.refl _) (bj s (D w) (m+1))).toEquiv.subsingleton_congr.mpr
     (by rw[h1];exact a3) else (zs (m+1) h1).2⟩
 else ⟨(ej (hvan v m hm)).1,(ej (hvan v m hm)).2⟩
def jc{X Y Z:QB K V}(f:Hom X Y)(g:Hom Y Z)(h:g.comp f= .zero X Z):Hom (cB f) Z:=
 ⟨λu v=>liftQ _ (g.p u v) λ_ hx=>by
    obtain⟨x,rfl⟩:=nv hx
    exact z5 (λk:Hom _ _=>k.p u v x) h,λe v=>nZ λy=>g.J e v y,λe u=>nZ λy=>g.G e u y⟩
lemma it(C:ac K V)(k:ℤ):(C.d k).comp (aZ C k)= .zero _ _:=
 Hom.ext λu v z=>
  ((by
   rintro a b (e:a=b) (w:(C.o a).S u v);cases e;rfl:
   ∀a b (e:a=b) (w:(C.o a).S u v),(C.d b).p u v ((ah (F:=C.o) e).p u v w)=(ah (F:=C.o) (z5 (· - 1) e)).p u v ((C.d a).p u v w))
   (k+1-1) k (ov k 1) ((C.d (k+1)).p u v z)).trans<|(z5 _ (z5 (λq:Hom _ _=>q.p u v z) (C.dd (k+1)))).trans (t5 _)
def bC (k:ℤ) (C:ac K V):ac K V where
 o n:=if n<k then C.o n else if n=k then cB (aZ C k) else dM
 d n:=if h1:n<k then (aG (t7 (by omega:n-1<k)).symm).comp
   ((C.d n).comp (aG (t7 h1)))
  else if h2:n=k then (aG (show C.o (k-1)=
    if n-1<k then C.o (n-1) else if n-1=k then cB (aZ C k) else dM
    by subst h2;exact(t7 (by omega:n-1<n)).symm)).comp
   ((jc (aZ C k) (C.d k) (it C k)).comp
    (aG (show(if n<k then C.o n else if n=k then cB (aZ C k) else dM)=
     cB (aZ C k) by rw[t6 h1,t7 h2])))
  else .zero _ _
 dd n:=Hom.ext λu v x=>by
  have he {X Y:QB K V} (h:X=Y) (z):(aG h).p u v ((aG h.symm).p u v z)=
   z:=by cases h;rfl
  have ad (P:Prop) [Decidable P]{A B:QB K V} (t:P->Hom A B) (e:¬P->Hom A B) (z):
   (dite P t e).p u v z=if h:P then (t h).p u v z else (e h).p u v z:=by split_ifs <;> rfl
  simp only[Hom.comp,x9,ad]
  by_cases h1:n<k
  ·
   rw[s8 h1,s8 (by omega),he]
   have hd:(C.d (n-1)).p u v ((C.d n).p u v ((aG (t7 h1)).p u v x))=0:=
    z5 (λq:Hom _ _=>q.p u v _) (C.dd n)
   exact(z5 ((aG _).p u v) hd).trans (t5 _)
  ·
   by_cases h2:n=k
   ·
    subst h2;rw[s9 h1];rw[s8 rfl];rw[s8 (by omega)];rw[he]
    have ek:(if n<n then C.o n else if n=n then cB (aZ C n) else dM)=
     cB (aZ C n):=by rw[t6 h1,t7 rfl]
    obtain⟨y,hy⟩:=oB _ ((aG ek).p u v x)
    rw[<-hy]
    have hd:(C.d (n-1)).p u v ((C.d n).p u v y)=0:=
     z5 (λq:Hom _ _=>q.p u v y) (C.dd n)
    exact(z5 ((aG _).p u v) hd).trans (t5 _)
   ·
    rw[s9 h1,s9 h2]
    by_cases h3:n-1<k
    ·
     rw[s8 h3]
     exact(z5 ((aG _).p u v)
      ((z5 ((C.d (n-1)).p u v) (t5 _)).trans (t5 _))).trans (t5 _)
    ·
     rw[s9 h3]
     by_cases h4:n-1=k
     ·
      rw[s8 h4]
      exact(z5 ((aG _).p u v)
       ((z5 ((jc _ _ _).p u v) (t5 _)).trans (t5 _))).trans
       (t5 _)
     · rw[s9 h4];rfl
def eJ(k n:ℤ)(C:ac K V):Hom (C.o n) ((bC k C).o n):=
 if h1:n<k then aG (show C.o n=(bC k C).o n by dsimp[bC];rw[if_pos h1])
 else if h2:n=k then (aG (show(bC k C).o n=cB (aZ C k) by
   dsimp[bC];rw[if_neg h1,if_pos h2]).symm).comp
  ((mC (aZ C k)).comp (aG (z5 C.o h2)))
 else .zero _ _
def df (k:ℤ) (C:ac K V):bc C (bC k C) where
 f n:=eJ k n C
 C n:=Hom.ext λu v x=>by
  have he {X Y:QB K V} (h:X=Y) (z):(aG h).p u v ((aG h.symm).p u v z)=
   z:=by cases h;rfl
  change ((bC k C).d n).p u v ((eJ k n C).p u v x)=
   (eJ k (n-1) C).p u v ((C.d n).p u v x)
  dsimp only[bC,eJ]
  by_cases h1:n<k
  ·
   have h1':n-1<k:=by omega
   simp only[h1,h1',↓reduceDIte]
   exact z5 ((aG _).p u v) (z5 ((C.d n).p u v) (he _ x))
  ·
   by_cases h2:n=k
   ·
    subst h2;have h1':n-1<n:=by omega
    simp only[h1,h1',↓reduceDIte]
    have ek:(if n<n then C.o n else if n=n then cB (aZ C n) else dM)=
      cB (aZ C n):=by rw[t6 h1,t7 rfl]
    exact z5 ((aG (show C.o (n-1)=
      if n-1<n then C.o (n-1) else if n-1=n then cB (aZ C n) else dM
      from (t7 h1').symm)).p u v)
     (z5 ((jc (aZ C n) (C.d n) (it C n)).p u v)
      (he ek (zK _ x)))
   ·
    have h1':¬n-1<k:=by omega
    simp only[h1,h2,h1',↓reduceDIte]
    by_cases h3:n-1=k
    ·
     simp only[h3,↓reduceDIte]
     have hq:zK (range ((aZ C k).p u v))
       ((aG (z5 C.o h3)).p u v ((C.d n).p u v x))=0:=
      (nW _).mpr<|nw
       ⟨(aG (z5 C.o (by omega:n=k+1))).p u v x,by
        have hc:∀{p q:ℤ}(ep:p=q) (z:(C.o p).S u v),(ah (F:=C.o) ep).p u v z=
           (aG (z5 C.o ep)).p u v z:=by rintro _ _ rfl _;rfl
        have hd:∀{p q:ℤ}(ep:p=q) (z:(C.o p).S u v),(C.d q).p u v ((aG (z5 C.o ep)).p u v z)=
           (aG (z5 C.o (z5 (· - 1) ep))).p u v
            ((C.d p).p u v z):=by rintro _ _ rfl _;rfl
        have hh:∀{p q r:ℤ}(e1:p=q) (e2:q=r) (z:(C.o p).S u v),(aG (z5 C.o e2)).p u v
           ((aG (z5 C.o e1)).p u v z)=
           (aG (z5 C.o (e1.trans e2))).p u v z:=by
         rintro _ _ _ rfl rfl _;rfl
        have en:n=k+1:=by omega
        exact(hc (ov k 1) _).trans ((z5 _ (hd en x)).trans
         (hh (z5 (· - 1) en) (ov k 1) _))⟩
     exact((z5 ((aG _).p u v) hq).trans (t5 _)).symm
    · simp only[h3,↓reduceDIte];rfl
lemma kA (k:ℤ) (C:ac K V):
  (∀n ≤ k,∀u v,oN ((an (aJ v (df k C)) n).p u))/\
  (∀n,k<n->∀v,b4 (a5 (aH v (bC k C)) n))/\
  (∀n v,(n<=k+1->b4 (a5 (b8 (aJ v (df k C))) n))/\
   (k+1<n->zN (aX (a5 (b8 (aJ v (df k C))) n)
    (a5 (aH v C) (n-1))))):=by
 let T:=bC k C;let τ:=df k C
 have ho {X Y:QB K V} (e:X=Y) (u v z):
   (aG e).p u v ((aG e.symm).p u v z)=z:=by cases e;rfl
 have tss (n) (hn:k<n) (u v):Subsingleton ((T.o n).S u v):=by dsimp[T,bC];rw[if_neg (by omega:¬n<k),if_neg (by omega:¬n=k)];exact b5 u v
 have hgt (n) (hn:k<n) (v:V):b4 (a5 (aH v T) n):=λu=>
  kG _ ⟨λ_ _=>oq ((tss n hn u v).elim _ _)⟩
 have hle (n) (hn:n<=k) (u v):
   oN ((an (aJ v τ) n).p u):=by
  have j (m) (hm:m<=k):oL ((τ.f m).p u v):=λy=>by
   dsimp[τ,df,eJ];by_cases h1:m<k
   · rw[s8 h1];exact⟨_,ho (t7 h1).symm u v y⟩
   ·
    obtain rfl:m=k:=by omega
    rw[s9 h1,s8 rfl]
    have he:T.o m=cB (aZ C m):=by dsimp[T,bC];rw[if_neg h1,if_pos rfl]
    obtain⟨x,hx⟩:=oB _ ((aG he).p u v y)
    exact⟨x,(z5 _ hx).trans (ho he.symm u v y)⟩
  have inf (m) (hm:m<k):oM ((τ.f m).p u v):=λa b h=>by
   have i (x):(aG (show T.o m=C.o m by dsimp[T,bC];rw[if_pos hm])).p u v ((τ.f m).p u v x)=x:=by dsimp[τ,df,eJ];rw[dif_pos hm];exact ho _ u v x
   rw[<-i a,<-i b,h]
  have cd (m x):=z5 (λq:Hom _ _=>q.p u v x) (τ.C m)
  refine⟨o0 λa b h=>?_,nZ λy=>by
   obtain⟨x,hx⟩:=j n hn y.1
   exact⟨Submodule.Quotient.mk
     ⟨x,inf (n-1) (by omega) (((cd n x).symm.trans
      ((z5 _ hx).trans y.2)).trans ((τ.f (n-1)).p u v).map_zero.symm)⟩,z5 (zK _) (oq hx)⟩⟩
  obtain⟨y,hy⟩:=nv ((nX _).mp h)
  by_cases c:n<k
  ·
   obtain⟨w,rfl⟩:=j (n+1) (by omega) y
   refine(nX _).mpr (nw ⟨w,oq (inf n c ?_)⟩)
   have:(τ.f n).p u v ((aK (aH v C) n).p u w)=
     (aK (aH v T) n).p u ((τ.f (n+1)).p u v w):=
    ((by
     rintro _ _ rfl _;rfl:∀{p q:ℤ}(e:p=q) (r:(C.o p).S u v),(τ.f q).p u v ((a4 (F:=(aH v C).o) e).p u r)=(a4 (F:=(aH v T).o) e).p u ((τ.f p).p u v r))
     (ov n 1) _).trans (z5 _ (cd _ w).symm)
   change (τ.f n).p u v ((aK (aH v C) n).p u w)=(τ.f n).p u v (a.1-b.1)
   rw[this];exact(z5 Subtype.val hy).trans (r4 ((τ.f n).p u v) a.1 b.1).symm
  ·
   obtain rfl:n=k:=by omega
   have h0:(τ.f n).p u v (a.1-b.1)=0:=by
    have hy':(aK (aH v T) n).p u y=
      (τ.f n).p u v a.1-(τ.f n).p u v b.1:=z5 Subtype.val hy
    exact(r4 ((τ.f n).p u v) a.1 b.1).trans<|hy'.symm.trans<|(z5 ((aK (aH v T) n).p u) ((tss (n+1) (by omega) u v).elim y 0)).trans
      ((aK (aH v T) n).p u).map_zero
   dsimp[τ,df,eJ] at h0;rw[dif_neg c,dif_pos rfl] at h0
   have he:T.o n=cB (aZ C n):=by dsimp[T,bC];rw[if_neg c,if_pos rfl]
   obtain⟨w,hw⟩:=nv<|(nW _).mp
    ((ho he u v _).symm.trans ((z5 ((aG he).p u v) h0).trans (t5 _)))
   exact(nX _).mpr<|nw
    ⟨w,oq (((by
     rintro _ _ rfl _;rfl:
     ∀{p q:ℤ}(e:p=q) (r:(C.o p).S u v),(a4 (F:=(aH v C).o) e).p u r=(ah (F:=C.o) e).p u v r)
     (ov n 1) _).trans hw)⟩
 refine⟨hle,hgt,λn v=>⟨λhn u=>⟨λx y=>nJ ?_⟩,λhn=>?_⟩⟩
 ·
  obtain⟨_,π,x1,x2,x3⟩:=cJ (aJ v τ) n
  obtain⟨w,hw⟩:=(x2 u (x-y)).mp ((hle (n-1) (by omega) u v).1
   (((x3 u _).mpr ⟨x-y,rfl⟩).trans (t5 _).symm))
  rw[<-hw]
  by_cases h:n<=k
  · obtain⟨z,rfl⟩:=(hle n h u v).2 w;exact(x1 u _).mpr ⟨z,rfl⟩
  · rw[(hgt n (by omega) v u).elim w 0,t5]
 ·
  obtain⟨_,π,_,x2,x3⟩:=cJ (aJ v τ) n
  exact⟨az π λu=>⟨λx y h=>nJ<|by
    obtain⟨w,hw⟩:=(x2 u (x-y)).mp (by rw[r4,h,sub_self])
    rw[<-hw,(hgt n (by omega) v u).elim w 0,t5],λy=>(x3 u y).mp ((hgt (n-1) (by omega) v u).elim _ 0)⟩⟩
def dV(M:aa K V):V->ℚ:=λu=>c8 M u
def bP[zI V][zA V](x y:V->ℚ): ℚ:=(∑u,x u*y u)-∑u,∑w,(card (u⟶w): ℚ)*x w*y u
def fa[zI V][zA V][zB V]:(V->ℚ)→ₗ[ℚ](V->ℚ):=
 ⟨⟨λx u=>-(∑v,x v*card (zR v u)) +
    ∑v,∑w,(card (v⟶w): ℚ)*x w*card (zR v u),λ_ _=>z1 λ_=>by simp only[Pi.add_apply,add_mul,mul_add,x7];abel⟩,λ_ _=>z1 λ_=>by
   simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,mul_neg,q8]
   exact z6 (· + ·) (z5 Neg.neg (zC λ_ _=>by ring))
    (zC λ_ _=>zC λ_ _=>by ring)⟩
lemma kr [zI V][zA V]
  [zB V]:oM (fa (V:=V)):=λa b h=>
 nJ<|z1 λu=>by
  classical
  set d:=a-b
  have j (v z:V):(card (zR v z): ℚ) -
    ∑w,(card (w⟶z): ℚ)*card (zR v w)=
    if v=z then 1 else 0:=by
   have hc:=eE v z
   have hq:(card (zR v z): ℚ)=(if v=z then 1 else 0) +
     ∑w,(card (w⟶z): ℚ)*card (zR v w):=by
    by_cases e:v=z <;> simp only[e,↓reduceDIte,↓reduceIte] at hc⊢<;> exact_mod_cast hc
   linarith
  have hd0 (w:V):fa d w=0:=by rw[r4,h,sub_self];rfl
  let y (v:V): ℚ:=-d v+∑z,(card (v⟶z): ℚ)*d z
  have c (w:V):fa d w=∑v,y v*card (zR v w):=by simp only[fa,y,LinearMap.coe_mk,AddHom.coe_mk,add_mul,neg_mul,o1,oa,o7]
  have hy (z:V):y z=0:=by
   have h1:fa d z-∑w,(card (w⟶z): ℚ)*fa d w=0:=by simp[hd0]
   have h2:fa d z-∑w,(card (w⟶z): ℚ)*fa d w=
     ∑v,y v*if v=z then 1 else 0:=by
    simp_rw [<-j,c,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    rw[o8]
    exact z5 (_ - ·) (zC λ_ _=>
     zC λ_ _=>by ring)
   rw[h2,r8 z (λ_ _ g=>by rw[t6 g,mul_zero])
    (λg=>(g (mem_univ z)).elim),t7 rfl,mul_one] at h1
   exact h1
  have hsum:(∑v,y v*card (zR u v))= -d u:=by
   have h1:(∑v,y v*card (zR u v))=
     -(∑z,d z*(if u=z then 1 else 0)):=by
    simp_rw [<-j,y,add_mul,neg_mul,x7,Finset.sum_neg_distrib,o7,mul_sub,o9,o6]
    have hs:(∑v,∑z,(card (v⟶z): ℚ)*d z*card (zR u v))=
      ∑z,∑v,d z*((card (v⟶z): ℚ)*card (zR u v)):=
     Finset.sum_comm.trans (zC λ_ _=>
      zC λ_ _=>by ring)
    rw[hs];abel
   rw[h1,r8 u (λ_ _ g=>by rw[t6 g.symm,mul_zero])
    (λg=>(g (mem_univ u)).elim),t7 rfl,mul_one]
  have h0:(∑v,y v*card (zR u v))=0:=by simp[hy]
  exact neg_eq_zero.mp (hsum.symm.trans h0)
lemma fT[zI V][zA V](ht:∀x:V->ℤ,x≠0->0<m4 x){x:V->ℤ}(hx:x≠0):0<bP (V:=
  V) (λu=>x u) (λu=>x u):=by
 have:bP (V:=V) (λu=>x u) (λu=>x u)=m4 x:=by unfold bP m4 av;push_cast;rfl
 rw[this];exact_mod_cast ht x hx
lemma gN [zI V][zA V]
  {M N:aa K V} (hM:ab M) (c:ab N) (h0:dI M N):
  bP (dV M) (dV N)=0:=by
 have he:=dY hM c;have:=h0.1;have:=h0.2
 rw[oj,oj] at he
 have:bP (dV M) (dV N)=av (c8 M) (c8 N):=by unfold bP av dV;push_cast;rfl
 rw[this,<-he];norm_num
def jj(U:fO K V):Submodule ℚ (V->ℚ):=Submodule.span ℚ {x | ∃M,U M/\x=dV M}
def fl[zI V][zA V][zB V]:ℕ->ac K V->ac K V
 | 0,C=>C | t+1,C=>aD (fl t C)
lemma lS[zI V][zA V][zB V](t:ℕ)(C:ac K V):fl t C=(aD (K:=
  K))^[t] C:=by
 induction t with
 | zero=>rfl
 | succ t ih=>exact(z5 aD ih).trans (oA _ t C).symm
structure jG (K V:Type) [Field K][zI V][zE V][Quiver.{1} V]
  [zA V][zB V]
  [zG V] (t:ℕ) where
 G:fO K V
 b:ℤ
 E:ac K V
 f:bc (fl t (a9 0 cz)) E
 hEb:zN (d0 (ap E b) (bL t))
 hEne:∀n,n≠b->ay (ap E n)
 hcone:∀v n,d6 G (a5 (b8 (aJ v f)) n)
 hperp:∀v,jh (d6 G) (cA v (bL t))
def db[zI V][zA V][zB V](v:V)(C:ac K V)(n:ℤ):aX (a5 (aH v (aj C)) n) (a5 (au (aH v C)) n):=
 cy (C:=aH v (aj C)) (D:=au (aH v C))
  ⟨λ_=>⟨λ_=>⟨⟨λx=>x,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_=>a6.ext<|z1 λ_=>nM λ_=>zP rfl (z2 λ_ _=>(t8 _).symm)⟩
  ⟨λ_=>⟨λ_=>⟨⟨λx=>x,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_=>a6.ext<|z1 λ_=>nM λ_=>zP rfl (z2 λ_ _=>t8 _)⟩
  (λ_ _ _=>rfl) (λ_ _ _=>rfl) n
def i9 (s:ℤ) (C:ac K V) (n:ℤ):
  d0 (ap (bE s C) n) (ap C (n-s)):=by
 have e1:n+1-s=n-s+1:=by omega
 have e2:n-s-1=n-1-s:=by omega
 have j {a b:ℤ} (h:a=b) (u v):
    oM ((ah (F:=C.o) h).p u v):=by cases h;exact λ_ _ g=>g
 have cs {a b:ℤ} (h:a=b) (u v x):
    (ah (F:=C.o) h.symm).p u v ((ah (F:=C.o) h).p u v x)=x:=by
  cases h;rfl
 have cf {p q:ℤ} (h:p=q) (u v) (z:(C.o (p-s)).S u v):
    (ah (F:=(bE s C).o) h).p u v z=
     (ah (F:=C.o) (z5 (· - s) h)).p u v z:=by cases h;rfl
 have cc {a b c:ℤ} (h1:a=b) (h2:b=c) (u v) (z:(C.o a).S u v):
    (ah (F:=C.o) h2).p u v ((ah (F:=C.o) h1).p u v z)=
     (ah (F:=C.o) (h1.trans h2)).p u v z:=by cases h1;cases h2;rfl
 have cd {a b:ℤ} (h:a=b) (u v) (z:(C.o a).S u v):
    (C.d b).p u v ((ah (F:=C.o) h).p u v z)=
     (ah (F:=C.o) (z5 (· - 1) h)).p u v ((C.d a).p u v z):=by
  cases h;rfl
 have e (u v) (w:(C.o (n+1-s)).S u v):
    (aZ (bE s C) n).p u v w=(aZ C (n-s)).p u v ((ah (F:=C.o) e1).p u v w):=
  (cf (ov n 1) u v _).trans<|(cc _ _ u v _).trans ((cc _ _ u v _).symm.trans (z5 _ (cd e1 u v w).symm))
 let f0(u v):ker (((bE s C).d n).p u v)→ₗ[K](ap C (n-s)).S u v:=⟨⟨λx=>Submodule.Quotient.mk ⟨x.1,j e2 u v ((x.2:(ah (F:=C.o) e2).p u v ((C.d (n-s)).p u v x.1)=0).trans (t5 _).symm)⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩
 refine cX ⟨λu v=>liftQ _ (f0 u v) (λx hm=>by obtain⟨w,hw⟩:=nv hm;exact(nW _).mpr<|nw ⟨(ah (F:=C.o) e1).p u v w,oq<|(e u v w).symm.trans (z5 Subtype.val hw)⟩),λ_ _=>nZ λ_=>rfl,λ_ _=>nZ λ_=>rfl⟩ λu v=>⟨o0 λx y h=>?_,nZ λy=>⟨Submodule.Quotient.mk ⟨y.1,show(ah (F:=C.o) e2).p u v ((C.d (n-s)).p u v y.1)=0 from (z5 _ y.2).trans (t5 _)⟩,rfl⟩⟩
 obtain⟨w,hw⟩:=nv ((nX _).mp h);exact(nX _).mpr<|nw ⟨(ah (F:=C.o) e1.symm).p u v w,oq<|(e u v _).trans ((z5 _ (cs e1.symm u v w)).trans (z5 Subtype.val hw))⟩
lemma ll[zI V][zA V][zB V]{E:ac K V}{b:ℤ}{X:QB K V}(hEb:d0 (ap E b) X)(hEne:∀n,n≠b->ay (ap E n)):(∀k:Fin 3,zN (d0 (ap (aD E) (b+k.1)) (bY X k)))/\ (∀n,n≠b->n≠b+1->n≠b+2->ay (ap (aD E) n)):=by
 have e:be (aD E) (bE b (aD (a9 0 X))):=
  .trans _ _ _ (gJ (.trans _ _ _ (cN E b hEne) (.trans _ _ _
   (bi b hEb) (.symm _ _ (by have h0:=bD b 0 X;rwa [t8] at h0)))))
   (jo b _)
 obtain⟨j,c⟩:=cO X
 exact⟨λk=>⟨((cv e (b+k.1)).some.trans ((i9 b _ (b+k.1)).trans
   (by rw[ow];exact .refl _))).trans (j k).some⟩,λn h0 h1 h2=>(bl ((cv e n).some.trans
   (i9 b _ n))).mpr (c (n-b) (by omega) (by omega) (by omega))⟩
lemma jb [zI V][zE V][zA V]
  [zB V][zG V]
  (hQ:pj V) (q:ℕ):
  be ((aj (K:=K))^[q*w6 V] (a9 0 (cz (V:=V))))
   (a9 ((q:ℤ)*((w6 V:ℤ)-2)) cz):=by
 set h:=w6 V
 have hcs (m) (s:ℤ) (C:ac K V):
   be ((aj (K:=K))^[m] (bE s C)) (bE s ((aj (K:=K))^[m] C)):=by
  induction m generalizing C with
  | zero=>exact .refl _
  | succ m ih=>
    simp only[y9]
    exact .trans _ _ _ (bH (ih C)) (gl s _)
 induction q with
 | zero=>simpa using .refl _
 | succ q ih=>
  rw[Nat.succ_mul,add_comm,v3]
  set d:ℤ:=q*((h:ℤ)-2)
  refine .trans _ _ _ (bv h (.trans _ _ _ ih (.symm _ _
   (by have h0:=bD d 0 (cz (K:=K) (V:=V));rwa [t8] at h0)))) (.trans _ _ _ (hcs h d _)
   (.trans _ _ _ (fW d (ey hQ)) ?_))
  have:((q+1:ℕ):ℤ)*((h:ℤ)-2)=(h-2)+d:=by push_cast;dsimp[d];ring
  change be (bE d (a9 (h-2) cz)) _;rw[this];exact bD d (h-2) cz
def d7[zI V][zA V][zB V]:ℕ->ax K V->ax K V
 | 0,C=>C | r+1,C=>au (d7 r C)
def fg[zI V][zA V][zB V]:∀r {C D:ax K V},aq C D->aq (d7 r C) (d7 r D)
 | 0,_,_,φ=>φ | r+1,_,_,φ=>dQ (fg r φ)
lemma jn[zI V][zA V][zB V](r:ℕ)(C:ax K V):d7 r C=(au (K:=
  K))^[r] C:=by
 induction r with
 | zero=>rfl
 | succ r ih=>exact(z5 au ih).trans (oA _ r C).symm
lemma lT [zI V][zE V][zA V]
  [zB V][zG V]
  (hQ:pj V) (t:ℕ) (S:jG K V t)
  (hψc:∀v n,dX (d6 S.G) (a5 (b8 (aJ v (ip S.f))) n))
  (hps:∀w n,jh (dX (d6 S.G)) (a5 (aH w (aD S.E)) n))
  (hfN:∀w n,ab (a5 (aH w (aD S.E)) n))
  (k g:Fin 3) (hgk:g.1<k.1) (v w:V):
  dI (a5 (aH v (aD S.E)) (S.b+k.1))
   (a5 (aH w (aD S.E)) (S.b+g.1)):=by
 let ψ0:=ip S.f
 have heq:(aD (K:=K))^[t+1] (a9 0 (cz (V:=V)))=
   aD (fl t (a9 0 cz)):=(lS (t+1) _).symm
 obtain⟨_,_,D,_,hh,_⟩:=co hQ
 set h:=w6 V;have hge:2<=h:=hh▸D.Y
 let q:=(2*(t+1)-1) / h;let p:=(q+1)*h-2*(t+1)
 have a0:p+2*(t+1)=(q+1)*h:=by
  have hlt:2*(t+1)-1<(q+1)*h:=
   (Nat.div_lt_iff_lt_mul (by omega:0<h)).mp (Nat.lt_succ_self q)
  dsimp only[p];omega
 have a3 (r u n):(dX^[r] (dX (d6 S.G)))
   (a5 (b8 (fg r (aJ u ψ0))) n):=by
  induction r generalizing n with
  | zero=>exact hψc u n
  | succ r ih=>
   have hf (m):ab (a5 (b8 (fg r (aJ u ψ0))) m):=by
    cases r
    · exact(ih m).1
    · have h':=ih m;rw[oA] at h';exact h'.1
   rw[oA]
   exact ig _ hf ih n
 let c:ℤ:=((q+1:ℕ):ℤ)*(h-2)
 have hZq:be ((aj (K:=K))^[p] ((aD)^[t+1] (a9 0 cz))) (a9 c cz):=
  .trans _ _ _ (bv p (iP (t+1)))
   (by rw[<-v3,a0];exact jb hQ (q+1))
 have ad (r) (C:ac K V) (u):
   ∃(α:aq (d7 r (aH u C)) (aH u ((aj)^[r] C)))
    (β:aq (aH u ((aj)^[r] C)) (d7 r (aH u C))),(∀m a x,(β.f m).p a ((α.f m).p a x)=x)/\
    (∀m a y,(α.f m).p a ((β.f m).p a y)=y):=by
  induction r with
  | zero=>
    exact⟨⟨λ_=> .id _,λ_=>rfl⟩,⟨λ_=> .id _,λ_=>rfl⟩,λ_ _ _=>rfl,λ_ _ _=>rfl⟩
  | succ r ih=>
   rw[oA];obtain⟨α,β,h1,h2⟩:=ih
   let α':=dQ α;let β':=dQ β
   exact⟨⟨λm=>⟨λa=>(α'.f m).p a,λe x=>(α'.f m).C e x⟩,λm=>a6.ext<|z1 λa=>nM λx=>
       (show(((aH u (aj ((aj)^[r] C))).d m).p a ((α'.f m).p a x))=
          ((au (aH u ((aj)^[r] C))).d m).p a ((α'.f m).p a x) from
         zP rfl (z2 λ_ _=>t8 _)).trans
          (z5 (λk:a6 _ _=>k.p a x) (α'.C m))⟩,⟨λm=>⟨λa=>(β'.f m).p a,λe x=>(β'.f m).C e x⟩,λm=>a6.ext<|z1 λa=>nM λx=>(z5 (λk:a6 _ _=>k.p a x) (β'.C m)).trans (zP rfl (z2 λ_ _=>z5 ((β.f (m-1-1)).p _) (t8 _).symm))⟩,λm _ _=>zP (z2 λ_ _=>h1 m _ _) (z2 λ_ _=>h1 (m-1) _ _),λm _ _=>zP (z2 λ_ _=>h2 m _ _) (z2 λ_ _=>h2 (m-1) _ _)⟩
 have hci (u n):zN (aX
   (a5 (d7 p (aH u (aD (fl t (a9 0 (cz (V:=V))))))) n)
   (cA u (ap (a9 c (cz (K:=K) (V:=V))) n))):=
  let⟨α,β,h1,h2⟩:=ad p (aD (fl t (a9 0 (cz (V:=V))))) u
  ⟨(cy α β h1 h2 n).trans ((b6 u _ n).trans
   (fj u (cv (by rwa [<-heq]) n).some))⟩
 obtain⟨Wp,j⟩:∃W,dX^[p] (dX (d6 S.G))=d6 W:=by
  cases p
  · exact⟨_,rfl⟩
  · rw[oA];exact⟨_,rfl⟩
 have hdz:=lg (U:=Wp) c (λu=>fg p (aJ u ψ0))
  (λu=>⟨(hci u c).some.trans ((fj u (aN c cz).some).trans (gP u))⟩)
  (λu n hn=>bg (hci u n).some.symm λr=>cq c n hn cz r u)
  (λu n=>j▸a3 p u n)
  (λu n=>j▸jn p (aH u (aD S.E))▸(fZ p _ (hfN u) (hps u)).2 n) v w
 have pl (r) (s:ℤ) (hd:fQ (d7 r (aH v (aD S.E)))
   (dj s (d7 r (aH w (aD S.E))))):
   fQ (aH v (aD S.E)) (dj s (aH w (aD S.E))):=by
  induction r with
  | zero=>exact hd
  | succ r ih=>
   have fr (x):∀m,ab (a5 (d7 r (aH x (aD S.E))) m):=
    jn r (aH x (aD S.E))▸(fZ r _ (hfN x) (hps x)).1
   exact ih<|(fF (fr v) λm=>bm
    (bj s _ m).symm (fr w _)).mp λm=>
     ⟨(aT (.refl _) (dF s _ m).some.symm).toEquiv.subsingleton_congr.mp
        (hd m).1,(bO (.refl _) (dF s _ (m+1)).some.symm).toEquiv.subsingleton_congr.mp (hd m).2⟩
 let s0:ℤ:=(k.1:ℤ)-g.1
 have e0:aX (a5 (dj s0 (aH w (aD S.E))) (S.b+k.1))
   (a5 (aH w (aD S.E)) (S.b+g.1)):=
  (bj s0 _ _).trans (by
   have e:S.b+(k.1:ℤ)-s0=S.b+g.1:=by dsimp[s0];omega
   rw[e];exact .refl _)
 have e1:aX (a5 (dj (s0+1) (aH w (aD S.E))) (S.b+k.1+1))
   (a5 (aH w (aD S.E)) (S.b+g.1)):=
  (bj (s0+1) _ _).trans (by
   have e:S.b+(k.1:ℤ)+1-(s0+1)=S.b+g.1:=by dsimp[s0];omega
   rw[e];exact .refl _)
 exact⟨(aT (.refl _) e0).toEquiv.subsingleton_congr.mp
   (pl p s0 (hdz s0 (by omega)) (S.b+k.1)).1,(bO (.refl _) e1).toEquiv.subsingleton_congr.mp
   (pl p (s0+1) (hdz (s0+1) (by omega)) (S.b+k.1)).2⟩
lemma il[zI V][zA V][zB V]{U:fO K V}{C D:ac K V}(φ:bc C D)(hφ:∀v n,d6 U (a5 (b8 (aJ v φ)) n))(v:V)(n:ℤ):dX (d6 U) (a5 (b8 (aJ v (ip φ))) n):=
 f3 (cy
  (C:=b8 (dQ (aJ v (dz φ)))) (D:=b8 (aJ v (ip φ)))
  ⟨λ_=>⟨λ_=>⟨⟨λx=>x,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λm=>a6.ext<|z1 λ_=>nM λx=>
    zP (zP rfl (z2 λa q=>
     z5 (· + ((dz φ).f (m-1-1)).p a.2.1 v (x.2.2 a q)) (t8 _)))
     (zP rfl (z2 λ_ _=>z5 Neg.neg (t8 _)))⟩
  ⟨λ_=>⟨λ_=>⟨⟨λx=>x,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λm=>a6.ext<|z1 λ_=>nM λx=>
    zP (zP rfl (z2 λa q=>
     z5 (· + ((dz φ).f (m-1-1)).p a.2.1 v (x.2.2 a q)) (t8 _).symm))
     (zP rfl (z2 λ_ _=>z5 Neg.neg (t8 _).symm))⟩
  (λ_ _ _=>rfl) (λ_ _ _=>rfl) n)
  (ig _ (λm=>(gX φ hφ v m).1) (gX φ hφ v) n)
def nf [zI V][zE V][zA V]
  [zB V][zG V]
  (hQ:pj V) (t:ℕ) (S:jG K V t):jG K V (t+1):=
 let X:=bL (K:=K) (V:=V) t;let g:=cY X;let b':ℤ:=S.b+g.1
 let G':fO K V:=λZ=>j8 (d6 S.G) Z\/
  ∃(k:Fin 3)(v:V),g.1<k.1/\Z=cA v (bY X k)
 let τ:=df b' (aD S.E);let ψ0:=ip S.f
 have c:bL (K:=K) (V:=V) (t+1)=bY X g:=oA _ t _
 have hNH:=ll S.hEb.some S.hEne
 have hTP:=kA b' (aD S.E)
 {G:=G',b:=b',E:=bC b' (aD S.E)
  f:=⟨λm=>(τ.f m).comp (ψ0.f m),λm=>Hom.ext λu v x=>(z5 (λk:Hom _ _=>k.p u v ((ψ0.f m).p u v x)) (τ.C m)).trans (z5 ((τ.f (m-1)).p u v) (z5 (λk:Hom _ _=>k.p u v x) (ψ0.C m)))⟩
  hEb:=by
   let c1 (v):=b6 v (aD S.E) b'
   let c2 (v):=b6 v (bC b' (aD S.E)) b'
   have hf (u v) (z:ker (((aD S.E).d b').p u v)):
      ((c2 v).hom.p u) (((an (aJ v τ) b').p u) (((c1 v).inv.p u) (Submodule.Quotient.mk z)))=
      Submodule.Quotient.mk ⟨(τ.f b').p u v z.1,(z5 (λq:Hom _ _=>q.p u v z.1) (τ.C b')).trans ((z5 ((τ.f (b'-1)).p u v) z.2).trans ((τ.f (b'-1)).p u v).map_zero)⟩:=rfl
   refine⟨(cX (X:=ap (aD S.E) b') (Y:=ap (bC b' (aD S.E)) b')
    ⟨λu v=>((c2 v).hom.p u).comp
        (((an (aJ v τ) b').p u).comp ((c1 v).inv.p u)),λe v x=>
       (z5 ((c2 v).hom.p _)
         (z5 ((an (aJ v τ) b').p _) ((c1 v).inv.C e x))).trans<|(z5 ((c2 v).hom.p _) ((an (aJ v τ) b').C e _)).trans ((c2 v).hom.C e _),λ{v1 v2} e u=>nZ λz=>by
       let j:ker (((bC b' (aD S.E)).d b').p u v2)->
         (ap (bC b' (aD S.E)) b').S u v2:=Submodule.Quotient.mk
       refine(hf u v2 _).trans ((z5 j
         (oq ((τ.f b').G e u z.1))).trans
          (z5 ((ap (bC b' (aD S.E)) b').R e u) (hf u v1 z).symm))⟩
    λu v=>((c2 v).equiv u).bijective.comp ((hTP.1 b' le_rfl u v).comp ((c1 v).symm.equiv u).bijective)).symm.trans
     ((hNH.1 g).some.trans (by rw[c];exact .refl _))⟩
  hEne:=λn hn u v=>
   if hgt:b'<n then bg (b6 v _ n) (hTP.2.1 n hgt v) u else by
   have hz:ay (ap (aD S.E) n):=
    if h0:n=S.b then by rw[h0,<-t9 S.b];exact(bl (hNH.1 0).some).mpr (cP X 0 (by omega))
    else if h1:n=S.b+1 then by rw[h1];exact(bl (hNH.1 1).some).mpr (cP X 1 (by omega))
    else hNH.2 n h0 h1 (by have:=g.2;omega)
   have:Subsingleton ((cA v (ap (aD S.E) n)).S u):=hz u v
   exact((((b6 v (aD S.E) n).symm.equiv u).toEquiv.trans
    (.ofBijective _ (hTP.1 n (by omega) u v))).trans
     ((b6 v (bC b' (aD S.E)) n).equiv u).toEquiv).symm.subsingleton
  hcone:=λv n=>by
   let cf (k:Fin 3):=(b6 v _ (S.b+k.1)).trans (fj v (hNH.1 k).some)
   exact kY (aJ v ψ0) (aJ v τ)
    (λm=>let hc:=il S.f S.hcone v m
      ⟨hc.1,λ_ hN=>hc.2 λ_ h=>hN (.inl h)⟩)
    (λm=>if hm:m<=b'+1 then iG ((hTP.2.2 m v).1 hm)
      else f3 ((hTP.2.2 m v).2 (by omega)).some.symm<|if h1:m-1=S.b+1 then f3
          (show aX (a5 (aH v (aD S.E)) (m-1)) (cA v (bY X 1))
            by rw[h1];exact cf 1).symm
          (dS (λu=>fo (bz t) 1 u v) (.inr ⟨1,v,by omega,rfl⟩))
        else if h2:m-1=S.b+2 then f3
          (show aX (a5 (aH v (aD S.E)) (m-1)) (cA v (bY X 2))
            by rw[h2];exact cf 2).symm
          (dS (λu=>fo (bz t) 2 u v) (.inr ⟨2,v,by omega,rfl⟩))
        else iG (bg (b6 v _ _).symm
          λr=>hNH.2 _ (by omega) h1 h2 r v)) n
  hperp:=λw=>jN<|by
   have hR:=gW S.E S.b S.hEb.some S.hEne (bz t) S.hperp
   have hps (a m):jh (dX (d6 S.G)) (a5 (aH a (aD S.E)) m):=λ_ hM=>
    bT (.refl _) (db a (aR S.E) m).symm (gH (λs=>(hR a s).1) (λs=>(hR a s).2) m hM)
   have a0 (a m):ab (a5 (aH a (aD S.E)) m):=
    bm (db a (aR S.E) m).symm (g9 (λs=>(hR a s).1) m)
   let cf (a) (k:Fin 3):=(b6 a _ (S.b+k.1)).trans (fj a (hNH.1 k).some)
   rintro _ (hns | ⟨k,v,hgk,rfl⟩)
   · exact bT (.refl _) ((cf w g).trans (fj w (by rw[c];exact .refl _)))
      (hps w b' (dS (kH hns) hns))
   · exact bT (cf v k) ((cf w g).trans (fj w (by rw[c];exact .refl _)))
      (lT hQ t S (il S.f S.hcone) hps a0 k g hgk v w)}
def kN [zI V][zE V][zA V]
  [zB V][zG V]
  (hQ:pj V):∀t:ℕ,jG K V t
 | 0=>
  let c:bc (a9 0 (cz (K:=K) (V:=V))) (a9 0 cz):=
    ⟨λ_=> .id _,λ_=>rfl⟩
  ⟨λ_=>False,0,_,c,⟨(aN 0 cz).some.trans (cX
     ⟨λ_ _=> .id,λ_ _ _=>z1 λ_=>zC λ_ _=>ite_dec _ _,λ_ _ _=>z1 λ_=>zC λ_ _=>ite_dec _ _⟩
     λ_ _=>oi)⟩,λn hn=>cq 0 n hn cz,λv n=>iG λu=>⟨λx y=>nJ<|by
     obtain⟨_,_,h1,h2,h3⟩:=cJ (aJ v c) n
     have hi (m):∀z,(an (aJ v c) m).p u z=z:=
       nZ λ_=>rfl
     obtain⟨w,hw⟩:=(h2 u (x-y)).mp ((hi _ _).symm.trans ((h3 u _).mpr ⟨_,rfl⟩))
     rw[<-hw];exact(h1 u w).mpr ⟨w,hi n w⟩⟩,λ_=>jN λ_=>False.elim⟩
 | t+1=>nf hQ t (kN hQ t)
lemma dt [zI V][zE V][zA V]
  [zB V] (hQ:pj V) (t:ℕ):
  ¬ay (bL (K:=K) (V:=V) t):=by
 induction t with
 | zero=>
  obtain⟨_,hn,_,⟨e,_,_,_⟩,_,_⟩:=co hQ;let v:=e.symm ⟨0,by omega⟩
  exact λhz=>zero_ne_one (α:=K)<|by
   classical exact
   (z9 ((hz v v).elim 0 λp=>if p= .nil then 1 else 0) .nil).trans (t7 rfl)
 | succ t ih=>
    rw[bL,oA]
    exact fG (bB hQ (bz t) ih)
lemma gd[zI V][zA V]{S:Set (V->ℚ)}(L:(V->ℚ)→ₗ[ℚ](V->ℚ))(y:V->ℚ)(hS:∀x∈S,bP (L x) y=0){z:V->ℚ}(hz:z∈Submodule.span ℚ S):bP (L z) y=0:=
 Submodule.span_induction hS (by rw[t5];simp[bP])
  (λa b _ _ ha hb=>by
   have:bP (L (a+b)) y=bP (L a) y+bP (L b) y:=by rw[s5];simp only[bP,Pi.add_apply,add_mul,mul_add,x7];abel
   rw[this,ha,hb,t9])
  (λc a _ ha=>by
   have:bP (L (c•a)) y=c*bP (L a) y:=by
    rw[s7];simp only[bP,Pi.smul_apply,smul_eq_mul,mul_sub,q8]
    exact z6 (· - ·) (zC λ_ _=>by ring)
     (zC λ_ _=>zC λ_ _=>by ring)
   rw[this,ha,mul_zero]) hz
lemma fM [zI V][zA V]
  [zB V]{M:aa K V} (hM:ab M):
  dV (aW M)-dV (gk M)=fa (dV M):=z1 λu=>by
 have hu:=z9 (ez hM) u
 simp only[Pi.sub_apply,Pi.neg_apply,dH,av,eg] at hu
 have hq:(c8 (gk M) u: ℚ)-c8 (aW M) u=
   (∑W7,(c8 M W7: ℚ)*card (zR W7 u)) -
    ∑W7,∑w,(card (W7⟶w): ℚ)*c8 M w*card (zR W7 u):=by
  rw[neg_neg] at hu;exact_mod_cast hu
 have h1:(c8 (aW M) u: ℚ)-c8 (gk M) u=
   -(∑W7,(c8 M W7: ℚ)*card (zR W7 u)) +
    ∑W7,∑w,(card (W7⟶w): ℚ)*c8 M w*card (zR W7 u):=by
  linarith
 exact h1
lemma jR [zI V][zE V][zA V]
  [zB V][zG V]
  (hQ:pj V) (t:ℕ):
  let r (s):=finrank ℚ (jj (d6 (kN (K:=K) (V:=V) hQ s).G))
  r t<=card V-1/\r t<=r (t+1)/\
   (¬eG (bL (K:=K) (V:=V) t)->r t+1<=r (t+1)):=by
 intro r;obtain⟨_,_,D,ho,_,_⟩:=co hQ;have ht:=jI D ho
 set St:=kN (K:=K) (V:=V) hQ t
 set Lt:=jj (d6 St.G);set Lt1:=jj (d6 (kN (K:=K) hQ (t+1)).G)
 have hm:Lt.map fa<=Lt1:=Submodule.map_le_iff_le_comap.mpr<|Submodule.span_le.mpr
  λ_ ⟨M,hM,h⟩=>by
   rw[h];change fa (dV M)∈Lt1;rw[<-fM hM.1]
   exact Lt1.sub_mem
    (Submodule.subset_span ⟨_,dS (aQ hM.1) (.inl ⟨M,hM,hM.1,.inr rfl⟩),rfl⟩)
    (Submodule.subset_span ⟨_,dS (cI hM.1) (.inl ⟨M,hM,hM.1,.inl rfl⟩),rfl⟩)
 have hc {Z:QB K V} (hZ:∀u v,zF K (Z.S u v)) (hn:¬ay Z):
   ∃v,c8 (cA v Z)≠0:=by
  by_contra ha
  exact hn λu v=>(eT λa=>hZ a v).mp (not_not.mp (not_exists.mp ha v)) u
 have c:r t<=card V-1:=by
  obtain⟨v,hv⟩:=hc (bz t) (dt hQ t)
  have hlt:=Submodule.finrank_lt (s:=Lt) λe=>(fT ht hv).ne'<|gd LinearMap.id (dV (cA v (bL (K:=K) t)))
    (by rintro _ ⟨M,hM,rfl⟩;exact gN hM.1 (bz t · v) (St.hperp v hM))
    (e.symm▸Submodule.mem_top)
  rw[Module.finrank_pi (R:=ℚ)] at hlt
  have hlt':r t<card V:=hlt
  omega
 have j:finrank ℚ (Lt.map fa)=r t:=
  (Lt.equivMapOfInjective fa kr).finrank_eq.symm
 refine⟨c,j▸Submodule.finrank_mono hm,λhi=>?_⟩
 have hex:∃k:Fin 3,(cY (bL (K:=K) (V:=V) t)).1<k.1/\
   ¬ay (bY (bL (K:=K) (V:=V) t) k):=by
  by_contra ha;exact hi ⟨fG (bB hQ (bz t)
   (dt hQ t)),λk hk=>ou λh=>ha ⟨k,lt_of_le_of_ne (not_lt.mp λl=>h (cP _ k l)) (λe=>hk (ot e.symm)),h⟩⟩
 obtain⟨k,hgk,w⟩:=hex
 obtain⟨v,hv⟩:=hc (fo (bz t) k) w
 let Z:=cA v (bY (bL (K:=K) (V:=V) t) k)
 have hR:=gW (a9 0 (bL t)) 0 (aN 0 _).some
  (λm hm=>cq 0 m hm _) (bz t) St.hperp v
 have hZp:jh (dX (d6 St.G)) Z:=λ_ hM=>
  bT (.refl _) ((db v (aR (a9 0 (bL t))) k.1).symm.trans
   ((b6 v _ k.1).trans
    (fj v ((cO _).1 k).some)))
   (gH (λm=>(hR m).1) (λm=>(hR m).2) k.1 hM)
 have a0:dV Z∉Lt.map fa:=λ⟨z,hz,he⟩=>(fT ht hv).ne'<|by
  refine(z5 (bP · (dV Z)) he.symm).trans ?_
  exact gd fa (dV Z) (by
   rintro _ ⟨M,hM,rfl⟩;rw[<-fM hM.1]
   have:bP (dV (aW M)-dV (gk M)) (dV Z)=
     bP (dV (aW M)) (dV Z)-bP (dV (gk M)) (dV Z):=by
    simp only[bP,Pi.sub_apply,sub_mul,mul_sub,q7];abel
   rw[this,gN (aQ hM.1) (fo (bz t) k · v)
     (hZp (dS (aQ hM.1) ⟨M,hM,hM.1,.inr rfl⟩)),gN (cI hM.1) (fo (bz t) k · v) (hZp (dS (cI hM.1) ⟨M,hM,hM.1,.inl rfl⟩)),sub_self]) hz
 have h2:finrank ℚ (Lt.map fa)<r (t+1):=
  Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hm λe=>a0 (e▸Submodule.subset_span ⟨Z,dS (fo (bz t) k · v) (.inr ⟨k,v,hgk,rfl⟩),rfl⟩))
 rw[j] at h2;omega
lemma km [zI V][zE V][zA V][zB V] (t:ℕ) (hp:∀s,t<=s->eG (bL (K:=
  K) (V:=V) s)) (k:ℕ):
  be ((aD (K:=K))^[k] (a9 0 (bL (V:=V) t)))
   (a9 (∑j∈Finset.range k,((cY (bL (K:=K) (V:=V) (t+j))).1:ℤ))
    (bL (t+k))):=by
 induction k with
 | zero=>exact .refl _
 | succ k ih=>
  rw[oA,Finset.sum_range_succ]
  set d:ℤ:=∑j∈Finset.range k,((cY (bL (K:=K) (V:=V) (t+j))).1:ℤ)
  set X:=bL (K:=K) (V:=V) (t+k)
  classical
  refine .trans _ _ _ (gJ (.trans _ _ _ ih (.symm _ _ (by have h0:=bD d 0 X;rwa [t8] at h0))))
   (.trans _ _ _ (jo d _) (.trans _ _ _
    (fW d (gZ X _ (hp _ (by omega)).2)) ?_))
  rw[<-add_assoc,add_comm d]
  have c:bL (K:=K) (V:=V) (t+k+1)=m7 X:=
   oA (m7 (K:=K) (V:=V)) (t+k) cz
  rw[c];exact bD d (cY X).1 (m7 X)
end
end QB
section
open QB
lemma eH(K:Type)[Field K](V:Type)[zI V][zE V][Quiver.{1} V](hQ:pj V):(∃S:Finset ℕ,S.card<=card V-1/\ ∀t:ℕ,t∉S↔v8 K V (w5 K V t))/\ ∃l:ℕ,∀t:ℕ,l<=t->v8 K V (w5 K V t)/\ zN (w5 K V (t+w6 V)≅w5 K V t)/\ ∑j:Fin (w6 V),w4 K V (w5 K V (t+j.1))=2*w6 V-4:=by
 classical
 obtain⟨_,_,D,⟨eV,s1,s2,s3⟩,hh,_⟩:=co hQ;have w:ph V D.adj:=⟨eV,s1,s2,s3⟩;have:∀u v:V,zI (u⟶v):=λu v=>have:=s1 u v;.ofFinite _
 have:∀u v:V,zI (zR u v):=λu v=>
  have:=gM (fv D w) u v;.ofFinite _
 have hnz:=dt (K:=K) hQ
 have hi:=ki (bB (K:=K) hQ) hnz
 have hbr (t):w4 K V (w5 K V t)=(cY (bL (K:=K) (V:=V) t)).1/\
   (v8 K V (w5 K V t)↔eG (bL (K:=K) (V:=V) t)):=
  let⟨hg,hp,_⟩:=iU _ (bz t)
   (bB hQ (bz t) (hnz t))
  ⟨(dK (hi t).some.symm).trans hg,(jq (hi t).some.symm).trans hp⟩
 have hs:=jR (K:=K) hQ
 have hfb (N:ℕ):((Finset.range N).filter λt=>
   ¬eG (bL (K:=K) (V:=V) t)).card ≤
    finrank ℚ (jj (d6 (kN (K:=K) hQ N).G)):=by
  induction N with
  | zero=>exact Nat.zero_le _
  | succ N ih=>
   rw[Finset.range_add_one,Finset.filter_insert]
   by_cases h:¬eG (bL (K:=K) (V:=V) N)
   · rw[t7 h,Finset.card_insert_of_notMem λm=>(Finset.mem_range.mp (nH m).1).ne rfl];exact(Nat.succ_le_succ ih).trans ((hs N).2.2 h)
   · rw[t6 h];exact le_trans ih (hs N).2.1
 have c (T:Finset ℕ) (hT:∀t∈T,¬eG (bL (K:=K) (V:=V) t)):
   T.card<=card V-1:=
  (Finset.card_le_card λt m=>nI ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (T.le_sup (f:=id) m)),hT t m⟩).trans ((hfb _).trans (hs _).1)
 have⟨l,hl⟩:∃l,∀t,l<=t->eG (bL (K:=K) (V:=V) t):=by
  by_contra hne;simp only[not_exists,not_forall] at hne
  have hb (k:ℕ):∃T:Finset ℕ,T.card=k/\∀t∈T,¬eG (bL (K:=K) (V:=V) t):=by
   induction k with
   | zero=>exact⟨∅,rfl,by simp⟩
   | succ k ih=>
    obtain⟨T,hc,hT⟩:=ih;obtain⟨t,hle,ht⟩:=hne (T.sup id+1)
    exact⟨insert t T,by rw[Finset.card_insert_of_notMem λm=>
      hle.not_gt (Nat.lt_succ_of_le (T.le_sup (f:=id) m)),hc],λs m=>(Finset.mem_insert.mp m).elim (·▸ht) (hT s)⟩
  obtain⟨T,hc,hT⟩:=hb (card V)
  have:0<card V:=by rw[oh eV,og];exact D.root.pos
  have:=c T hT;omega
 refine⟨⟨(Finset.range l).filter λt=>¬eG (bL (K:=K) (V:=V) t),c _ λ_ m=>(nH m).2,λt=>?_⟩,l,λt ht=>?_⟩
 · simp only[(hbr t).2,Finset.mem_filter,Finset.mem_range,not_and,not_not];exact⟨λh=>if g:t<l then h g else hl t (by omega),λh _=>h⟩
 ·
  set h:=w6 V;have:=hh▸D.Y
  have e:=oC _ _ _
   (.symm _ _ (km t (λs g=>hl s (by omega)) h))
   (dT hQ (bL t) (bz t))
  set s1:ℤ:=∑j∈Finset.range h,((cY (bL (K:=K) (V:=V) (t+j))).1:ℤ)
  set d:ℤ:=2*(h-2)
  have hsd:s1=d:=ou λne=>hnz t<|(bl ((cv e d).some.trans (aN d _).some)).mp (cq s1 d (Ne.symm ne) _)
  refine⟨(hbr t).2.mpr (hl t ht),⟨(hi (t+h)).some.symm.trans ((m3 ((aN d _).some.symm.trans ((cv (hsd▸e) d).some.trans (aN d _).some))).trans (hi t).some)⟩,?_⟩
  simp_rw [(hbr _).1]
  have:((∑j:Fin h,(cY (bL (K:=K) (V:=V) (t+j.1))).1:ℕ):ℤ)=s1:=by rw[Nat.cast_sum];exact Fin.sum_univ_eq_sum_range (λj=>((cY (bL (K:=K) (V:=V) (t+j))).1:ℤ)) h
  omega
lemma fK (K:Type) [Field K]
  (V:Type) [zI V][zE V][Quiver.{1} V] (hQ:pj V):
  ∃l:ℕ,1<=w6 V/\
   ∀t:ℕ,l<=t->
    zN (w5 K V t≅w5 K V (t+w6 V)):=by
 obtain⟨_,_,D,_,hh,_⟩:=co hQ
 obtain⟨_,l,hl⟩:=eH K V hQ
 exact⟨l,by have:=D.Y;omega,λt ht=>⟨(hl t ht).2.1.some.symm⟩⟩
theorem u2 (K:Type) [Field K]
  (V:Type) [zI V][zE V][Quiver.{1} V] (hQ:pj V):
  ∃l m:ℕ,1<=m/\zN (w5 K V l≅w5 K V (l+m)):=by
 obtain⟨l,hm,hl⟩:=fK K V hQ
 exact⟨l,w6 V,hm,hl l le_rfl⟩
end
end M372270
end

theorem OMA.solution : type_of% @OMA.S_mo_372270.main := M372270.u2
