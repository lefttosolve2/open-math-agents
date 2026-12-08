import OMAStatements.S_mo_429437
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.SingleObj
import Mathlib.GroupTheory.SpecificGroups.Alternating
open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra Limits Opposite MonoidalClosed
open stdSimplex (isTerminalObj₀ face mem_face_iff opIso)
open Fin (last succAbove eq_zero val_succ val_castSucc rev_rev lt_def eq_succ_of_ne_zero succ_pred predAbove)
open ComposableArrows (ext₀ ext₁ ext₂ mk₁ mk₂)
open Classical (propDecidable)
open OMA.S_mo_429437 hiding main
open pushout (inl_desc inr_desc inl_desc_assoc inr_desc_assoc condition_assoc desc)
open Bool (and_eq_true)
open Nat (le_succ_of_le eq_zero_of_le_zero not_lt_zero le_add_right not_succ_le_zero succ_pos)
open Finset (card_le_univ mem_filter mem_univ min'_le min'_mem card_le_card)
open Function (Injective)
open Equiv (swap)
open BraidedCategory (braiding_naturality_right_assoc)
open MorphismProperty (comp_mem monomorphisms iSup_iff of_isIso)
open Subcomplex (image_le_iff image_eq_range)
open S.IsUniquelyCodimOneFace (iff)
open IsFinitelyPresentable (exists_hom_of_isColimit)
open Types.FilteredColimit (isColimit_eq_iff')
open Discrete (eq_of_hom)
open Quotient (inductionOn sound lift₂)
open Functor.PullbackObjObj (ofIsTerminal)
open SimplexCategory (eq_δ_of_mono)
open scoped Classical modelCategoryQuillen
noncomputable section
namespace M
abbrev z1{C}[Category C]:=@Category.assoc C _
abbrev z2{W X Y Z:SSet.{0}}{f:W⟶X}{g:W⟶Y}{k l:pushout f g⟶Z}:=pushout.hom_ext (f:=f) (g:=g) (k:=k) (l:=l)
abbrev z3{X Y Z:Type}(f:X⟶Y)(g:Y⟶Z)(x:X):=ConcreteCategory.comp_apply f g x
abbrev z4{X Y Z:SSet.{0}}{f:X⟶Y}{g:X⟶Z}:=pushout.condition (f:=f) (g:=g)
abbrev z5{X Y Z:SSet.{0}}{f:X⟶Z}{g:Y⟶Z}:=pullback.condition (f:=f) (g:=g)
abbrev z6{α p}:=@Subtype.val α p
abbrev z7(X:SSet.{0}):=tensorRight X
abbrev z8{α}[Preorder α]{a b:α}:=@homOfLE α _ a b
abbrev z9{α}[Preorder α]{a:α}:=@le_rfl α _ a
abbrev zA{α}[Preorder α]{a b:α}:=@le_of_eq α _ a b
abbrev zB{W X Y Z:SSet.{0}}(i:W⟶X)(p:Y⟶Z):=HasLiftingProperty i p
abbrev zC{α}(s:Setoid α):=Quotient.mk s
abbrev zD{C}[Quiver C]{X Y:C}:=@Quiver.Hom.op C _ X Y
abbrev zE{X Y}:=walkingIdempotent.map (X:=X) (Y:=Y)
abbrev zF:=curriedTensor SSet.{0}
abbrev zG{X Y}:=stdSimplex.{0}.map (X:=X) (Y:=Y)
abbrev zH{α}[Preorder α]{a b c:α}:=@le_trans α _ a b c
abbrev zI{α}[Preorder α]{a b c:α}:=@lt_trans α _ a b c
abbrev zJ{α}[LinearOrder α]{a b:α}:=@le_of_not_gt α _ a b
abbrev zK{X₁ X₂ Y₁ Y₂ i j}:=@anodyneExtensions_pushoutObjObjι X₁ X₂ Y₁ Y₂ i j
abbrev zL{α}[LinearOrder α]:=@le_total α _
abbrev zM{c:Prop}[h:Decidable c]:=@if_pos c h
abbrev zN{c:Prop}[h:Decidable c]:=@if_neg c h
abbrev zO{c:Prop}[h:Decidable c]:=@dif_pos c h
abbrev zP{c:Prop}[h:Decidable c]:=@dif_neg c h
abbrev zQ{α β γ}:=@congrArg₂ α β γ
abbrev zS(α:Type):=Discrete α
abbrev zT(C:Type)[Category C]:=nerve C
abbrev zU(α:Type):=Preorder α
abbrev zX:=propDecidable
abbrev zZ{α}{a b c:α}:=@Eq.trans α a b c
abbrev y0{α}{β:α->Sort _}{f g:(x:α)->β x}:=@funext α β f g
abbrev y1{α}[MulOneClass α]:=@mul_one α _
abbrev y2{α}[Semigroup α]:=@mul_assoc α _
abbrev j7{a b:SimplexCategory}(f:a⟶b):=f.toOrderHom
abbrev j8{a b:SimplexCategory}(f:a⟶b):=f.toOrderHom.monotone
abbrev j9{a b:SimplexCategory}(f:a⟶b){α}[zU α](g:α→o Fin (a.len+1)):=f.toOrderHom.comp g
abbrev y3{X Y Z:SSet.{0}}(f:X⟶Z)(g:Y⟶Z):=pullback f g
abbrev y4{X Y Z:SSet.{0}}(f:X⟶Y)(g:X⟶Z):=pushout f g
abbrev ka{α β}[zU α][zU β]{f g:α→o β}(h:∀ x,f x=g x):f=g:=OrderHom.ext _ _ (funext h)
abbrev kb{a b:SimplexCategory}{f g:a⟶b}(h:∀ x,j7 f x=j7 g x):f=g:=SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h))
abbrev kc{X Y:SSet.{0}}{f g:X⟶Y}(h:∀ n x,f.app n x=g.app n x):f=g:=NatTrans.ext (y0 fun n=>ConcreteCategory.hom_ext _ _ (h n))
abbrev kd{C}[Category C]{F G:C⥤Type}{f g:F⟶G}(h:f=g)(n:C):=ConcreteCategory.congr_hom (NatTrans.congr_app h n)
abbrev kk{α}{a b c:α}(p:b=a)(q:b=c):a=c:=p.symm.trans q
abbrev km(wZ v7:MorphismProperty SSet.{0})[wZ.HasFunctorialFactorization v7]:=MorphismProperty.functorialFactorizationData wZ v7
abbrev kn(X:SSet.{0}){n:ℕ}(x:X _⦋n⦌):=X.mem_nonDegenerate_iff_notMem_degenerate x
abbrev ko:=opFunctorCompOpFunctorIso.{0}.hom.app
abbrev kp{J}[Category J]{F:J⥤Type}{t:Cocone F}(h:IsColimit t):=Types.jointly_surjective_of_isColimit h
abbrev kq{a b f}:=@SimplexCategory.epi_iff_surjective a b f
abbrev ks:=Functor.PushoutObjObj.ofHasPushout (C₁:=SSet.{0}) (C₂:=SSet.{0}) (C₃:=SSet.{0})
abbrev kt{T X Y:SSet.{0}}(f g:T⟶X⊗Y):=CartesianMonoidalCategory.hom_ext f g
abbrev ku{C}[Category C][MonoidalCategory C][SymmetricCategory C](X Y:C){Z}(f:X⊗Y⟶Z):=SymmetricCategory.symmetry_assoc X Y f
abbrev kw{X}(A:Subcomplex X){n}(x:A _⦋n⦌):=SSet.Subcomplex.mem_nonDegenerate_iff A x
abbrev kx{X n}(x:X _⦋n⦌){m y}:=@SSet.Subcomplex.mem_ofSimplex_obj_iff.{0} X n x m y
abbrev ky{C}[Category C]{X:SimplicialObject C}{n}{i:Fin (n+1)}:=X.δ_comp_σ_self (i:=i)
abbrev kz{C}[Category C]{X:SimplicialObject C}{n}{i:Fin (n+1)}:=X.δ_comp_σ_succ (i:=i)
abbrev kA{T X Y:SSet.{0}}(f:T⟶X)(g:T⟶Y):=CartesianMonoidalCategory.lift f g
abbrev kB{n i}:=@SimplexCategory.δ_comp_σ_self n i
abbrev kC(X Y:SSet.{0}):=CartesianMonoidalCategory.fst X Y
abbrev kD(X Y:SSet.{0}):=CartesianMonoidalCategory.snd X Y
abbrev kE{n}{p:Fin (n+1)}:=@Fin.succAbove_right_injective n p
abbrev kF{n}(p:Fin (n+1))(i:Fin n):=Fin.succAbove_of_castSucc_lt p i
abbrev kG{n}(p:Fin (n+1))(i:Fin n):=Fin.succAbove_of_le_castSucc p i
abbrev kH{n}(p:Fin n)(i:Fin (n+1)):=Fin.predAbove_of_castSucc_lt p i
abbrev kI{n}(p:Fin n)(i:Fin (n+1)):=Fin.predAbove_of_le_castSucc p i
abbrev kJ:=SSet.innerAnodyneExtensions
abbrev kK{X n}:=(@SSet.yonedaEquiv.{0} X n).injective
abbrev kL{X Y:Type}{f g:X⟶Y}:=ConcreteCategory.congr_hom (f:=f) (g:=g)
abbrev kM{X Y:SSet.{0}}(f:X⟶Y):=NatTrans.mono_iff_mono_app f
abbrev kN{X:SSet.{0}}[X.Quasicategory]{n i}:=@SSet.Quasicategory.hornFilling.{0} X _ n i
abbrev kO{C}[Category C]{X:SimplicialObject C}{n}{i j:Fin (n+2)}:=X.δ_comp_δ (i:=i) (j:=j)
abbrev kP{α}{x y:α}:=(@Set.mem_singleton_iff α x y).mp
abbrev kQ{X Y:Type}(f g:X⟶Y):=ConcreteCategory.hom_ext f g
abbrev kR{n}(p:Fin n)(i:Fin (n+1)):=Fin.predAbove_of_lt_succ p i
abbrev kS{n}(p:Fin (n+1)):=Fin.strictMono_succAbove p
abbrev kT{n}{a b:Fin n}:=(@Fin.succ_le_succ_iff n a b).mpr
abbrev kU:=quasicategoryCoreFunctor
abbrev kV{X Y Z:SSet.{0}}(f:X⟶Y)(g:X⟶Z):=IsPushout.of_hasPushout f g
abbrev kW{n}{a b:Fin n}:=(@Fin.succ_le_succ_iff n a b).mp
abbrev kX{X:SSet.{0}}(f g:X⟶Δ[0]):=(stdSimplex.isTerminalObj₀.{0}).hom_ext f g
abbrev kY:=modelCategoryQuillen.J.{0}
abbrev kZ(X:SSet.{0}){a b c}(f:a⟶b)(g:b⟶c)(x:X.obj a):=Functor.map_comp_apply X f g x
abbrev k3{a b}(f:Fin (a+1) →o Fin (b+1)):⦋a⦌⟶⦋b⦌:=SimplexCategory.Hom.mk f
abbrev k4{α β}(e:α≃β)(y:β):=e.apply_symm_apply y
abbrev k5{X Y:SSet.{0}}{n}(f:Δ[n]⟶X)(g:X⟶Y):=SSet.yonedaEquiv_comp f g
abbrev k6{X n}:=(@SSet.yonedaEquiv.{0} X n).symm
abbrev k7:=SimplexCategory.const
abbrev k8{α}{p:α->Prop}(h:∃ x,p x):=Classical.choose_spec h
abbrev k9{b:Bool}:=(@Bool.eq_false_iff b).mpr
abbrev la{α}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:=(@mem_filter α p _ s a).mpr
abbrev lb:=IsWeaklyContractible
abbrev ld{J}[Category J]{C}[Category C]{D}[Category D]{K:J⥤C}{c:Cocone K}(F:C⥤D)[PreservesColimit K F](hc:IsColimit c):=isColimitOfPreserves F hc
abbrev lg{n m}:=@Nat.sub_le_sub_right n m
abbrev lh{X n}:=@SSet.Subcomplex.ofSimplex.{0} X n
abbrev lj{X Y Z W:SSet.{0}}(f:X⟶Y)(g:Y⟶(ihom Z).obj W):=MonoidalClosed.uncurry_natural_left f g
abbrev ll{C}[Category C](a:C):=ComposableArrows.mk₀ a
abbrev lm{α}{s:Finset α}{p:α->Prop}[DecidablePred p]{a:α}:=(@mem_filter α p _ s a).mp
abbrev ln{n m}:=@Nat.add_le_add_right n m
abbrev lo{X Y}:=@IsKanWeakEquivalence X Y
abbrev lp(X:SSet.{0}):=(stdSimplex.isTerminalObj₀.{0}).from X
abbrev lq{X Y}:=@SimplicialHomotopic X Y
abbrev lr{motive}:=@SimplexCategory.rec motive
abbrev ls:=IsCompactInCatInfty
abbrev lu{n m}:=(@SSet.stdSimplex.objEquiv.{0} n m).injective
abbrev lv{X A B}:=@SSet.Subcomplex.homOfLE.{0} X A B
abbrev lw{X Y}:=@SSet.opFunctor.{0}.map X Y
abbrev lx{X Y:Type}(f:X⟶Y):=CategoryTheory.mono_iff_injective f
abbrev ly:=Bool.false_ne_true
abbrev lz{α}[Fintype α](p:α->Prop)[DecidablePred p]:=(Finset.univ (α:=α)).filter p
abbrev lA{n m}:=@Nat.sub_add_cancel n m
abbrev lB{n}:=@Nat.pos_of_ne_zero n
abbrev lC{J}[SmallCategory J](F:J⥤SSet.{0}):=colimit.isColimit F
abbrev lD{X n i}:=SSet.horn.IsCompatible.{0} (X:=X) (n:=n) (i:=i)
abbrev lE{n}(i:Fin (n+1)){m}(x:(Δ[n]:SSet.{0}).obj m):=SSet.mem_horn_iff i x
abbrev lF{n}:=@SimplexCategory.δ n
abbrev lG{n}:=@SimplexCategory.σ n
abbrev lH:=SimplexCategoryᵒᵖ
abbrev lI{C}[Category C]{D}[Category D]{F G H:C⥤D}(α:F⟶G)(β:G⟶H)(X:C):=NatTrans.comp_app α β X
abbrev lJ{W X Y Z:SSet.{0}}{f:X⟶Z}{g:Y⟶Z}(h:W⟶X)(k:W⟶Y)(w:h≫f=k≫g):=pullback.lift_fst h k w
abbrev lK{W X Y Z:SSet.{0}}{f:X⟶Z}{g:Y⟶Z}(h:W⟶X)(k:W⟶Y)(w:h≫f=k≫g):=pullback.lift_snd h k w
abbrev lL{α}[Subsingleton α]:=Subsingleton.elim (α:=α)
abbrev lM{n}{a b:Fin (n+1)}:=@Fin.ne_last_of_lt n a b
abbrev lN{n m}:=@Nat.lt_succ_of_le n m
abbrev lO{m n}:=@Nat.le_of_lt_succ m n
abbrev lP:=quasicategoryCore
abbrev lQ:=walkingIdempotent
abbrev lR{X n}:=@SSet.yonedaEquiv.{0} X n
abbrev lS:=Nat.lt_succ_self
abbrev lU{C}[Category C]{X Y:C}(f:X⟶Y):=Category.id_comp f
abbrev lV{C}[Category C]{X Y:C}(f:X⟶Y):=Category.comp_id f
abbrev lW{X:SSet.{0}}(f g:X⟶⊤_ SSet.{0}):=terminal.hom_ext f g
abbrev lX{β:Type}{f g:β->SSet.{0}}(p:(b:β)->f b⟶g b):=Limits.Sigma.map p
abbrev lY(C:Type _)[Category C]:=ComposableArrows C
abbrev lZ{α}{p:α->Prop}(h:∃ x,p x):=Classical.choose h
abbrev l3{P:Sort _}{v1 v2:Bool}:=@Bool.noConfusion P v1 v2
abbrev l4{n}(p:Fin (n+1))(i:Fin n):=Fin.succAbove_ne p i
abbrev l5{n}(i:Fin n):=Fin.succ_ne_zero i
abbrev l6{n}{a b:Fin n}:=@Fin.val_ne_of_ne n a b
abbrev l7{n}{a b:Fin n}:=@Fin.ne_of_val_ne n a b
abbrev l8{n}{a b:Fin n}:=(@Fin.succ_inj n a b).mp
abbrev l9{α}[Fintype α]:=mem_univ (α:=α)
abbrev ma{C}[Category C]{W X Y Z:C}(f:W⟶X)(g:X⟶Y)(h:Y⟶Z):=z1 f g h
abbrev mb{J}[SmallCategory J](F:J⥤SSet.{0}):=colimit.cocone F
abbrev mc{n}{a b:Fin n}:=(@Fin.le_def n a b).mpr
abbrev md{n}{a b:Fin n}:=(@lt_def n a b).mpr
abbrev me{β:Type}(f:β->SSet.{0})(b:β):=Limits.Sigma.ι f b
abbrev mf:=SingleObj.star
abbrev mg:=sliceUnderProj
abbrev mh{α}[PartialOrder α]{a b:α}:=@lt_of_le_of_ne α _ a b
abbrev mi{α}[zU α]{a b c:α}:=@lt_of_le_of_lt α _ a b c
abbrev mj{n m}:=(@SSet.stdSimplex.objEquiv.{0} n m).symm
abbrev ml{X Y}:=@TypeCat.ofHom.{0} X Y
abbrev mm{X Y Z:SSet.{0}}(f:X⊗Y⟶Z):=MonoidalClosed.uncurry_curry f
abbrev mn{n}(i:Fin (n+1))(h:i≠0):=succ_pred i h
abbrev mo{X Y Z:SSet.{0}}(f:X⟶Z)(g:Y⟶Z):=pullback.fst f g
abbrev mq{X Y Z:SSet.{0}}(f:X⟶Z)(g:Y⟶Z):=pullback.snd f g
abbrev mr{α}:=Set.mem_univ (α:=α)
abbrev ms:=succ_pos
abbrev mt{m n}:=@coneShiftHom m n
abbrev mu{α}[zU α]{a b:α}:=@not_lt_of_ge α _ a b
abbrev mv{α}[zU α]:=@OrderHom.id α _
abbrev mw{α}{p:α->Prop}{a b:Subtype p}:=Subtype.ext (a1:=a) (a2:=b)
abbrev mx{n}(a:Fin (n+1)):=Fin.zero_le a
abbrev my{n}(i:Fin (n+1)):=Fin.le_last i
abbrev mz:=Nat.zero_le
abbrev mC:=Nat.le_succ
abbrev mD{α}[PartialOrder α]{a b:α}:=@le_antisymm α _ a b
abbrev mE:=Equiv.Perm
abbrev mF{X Y}:=@SSet.const.{0} X Y
abbrev mG{C:Sort _}:=@False.elim C
abbrev mH:=sliceUnder
abbrev mI{J}[SmallCategory J](F:J⥤SSet.{0})(j:J):=colimit.ι F j
abbrev mJ{W X Y Z:SSet.{0}}:=@IsPushout _ _ W X Y Z
abbrev mK:=SingleObj
abbrev mL{α}:=@Fin.elim0 α
abbrev mM{ι α}:=@Set.range ι α
abbrev mN{n m}:=@SSet.stdSimplex.objEquiv.{0} n m
abbrev mO(n:ℕ):=SSet.boundary.{0} n
abbrev mP:=SSet.{0}
abbrev mQ{α β}{p q:α×β}(a:p.1=q.1)(b:p.2=q.2):p=q:=Prod.ext a b
abbrev mR{α β w9 w6}:=@congrArg α β w9 w6
abbrev mS{α}[zU α]{a b:α}:=@le_of_lt α _ a b
abbrev mT{n}{a b:Fin n}:=@Fin.ext n a b
abbrev mU{α}[zU α](a:α):=le_refl a
abbrev mV{n}:=@SSet.horn.ι.{0} n
abbrev mW{a b}:=@absurd a b
abbrev mX{a b}:=@Or.inl a b
abbrev mY{a b}:=@Or.inr a b
structure bF(X:mP) (n:ℕ):Type where
 al:Fin (n+1)->Bool
 an:∀i j:Fin (n+1),i≤j->al j=true->al i=true
 ah:∀(m:ℕ) (φ:Fin (m+1) →o Fin (n+1)),(∀a:Fin (m+1),al (φ a)=false)->X _⦋m⦌
 am:∀(w8 xV:ℕ)(ψ:⦋w8⦌⟶⦋xV⦌) (φ:Fin (xV+1) →o Fin (n+1))
  (xE:∀a:Fin (xV+1),al (φ a)=false),ah w8 (φ.comp ψ.toOrderHom) (fun a=>xE (ψ.toOrderHom a))=X.map ψ.op (ah xV φ xE)
def bU(X:mP):mP where
 obj n:=bF X n.unop.len
 map θ:=ml fun s=>
  {al:=fun i=>s.al (θ.unop.toOrderHom i)
   an:=fun _ _ e f=>s.an _ _ ((j8 θ.unop) e) f
   ah:=fun m b a=>s.ah m ((j9 θ.unop) b) a
   am:=fun c d g b a=>s.am c d g ((j9 θ.unop) b) a}
 map_id _:=kQ _ _ fun _=>rfl
 map_comp _ _:=kQ _ _ fun _=>rfl
def aI(X:mP):X⟶bU X where
 app n:=ml fun σ=>
  {al:=fun _=>false
   an:=fun _ _ _ h=>h
   ah:=fun m b _=>X.map (op (k3 b:⦋m⦌⟶n.unop)) σ
   am:=fun _ d c b _=>kL
    (X.map_comp (op (k3 b:⦋d⦌⟶n.unop)) c.op) σ}
 naturality _ k θ:=kQ _ _ fun σ=>(fun(e f:∀(m:ℕ) (_:Fin (m+1) →o Fin (k.unop.len+1)),(∀_:Fin (m+1),false=false)->X _⦋m⦌) (l:e=f)
  (i:∀w8 d (c:⦋w8⦌⟶⦋d⦌) b xE,e w8 (b.comp (j7 c)) (fun a=>xE (j7 c a))=X.map c.op (e d b xE))
  (j:∀w8 d (c:⦋w8⦌⟶⦋d⦌) b xE,f w8 (b.comp (j7 c)) (fun a=>xE (j7 c a))=X.map c.op (f d b xE))=>Eq.rec (motive:=fun g _=>∀hg,bF.mk (fun _=>false) (fun _ _ _ h=>h) e i=bF.mk (fun _=>false) (fun _ _ _ h=>h) g hg)
   (fun _=>rfl) l j) _ _
  (y0 fun m=>y0 fun b=>y0 fun _=>(kL
   (X.map_comp θ (op (k3 b:⦋m⦌⟶k.unop))) σ).symm) _ _
def bp(X:mP):(bU X) _⦋0⦌ where
 al _:=true
 an _ _ _ h:=h
 ah _ _ xE:=l3 (xE 0)
 am _ _ _ _ xE:=l3 (xE 0)
def aK(X:mP):mP:=y4 (aI X) (lp X)
lemma aT{X Y Z:mP}{f g:Y⟶(ihom X).obj Z}(h:uncurry f=uncurry g):f=g:=by
 rw[<-curry_uncurry f,h,curry_uncurry]
lemma dc{A B E E' X X':mP}{i:A⟶B}{p':E'⟶X'}{t:E'⟶E}{b:X'⟶X}{p:E⟶X}(a:IsPullback p' t b p)[zB i p]:zB i p':=⟨fun{u v} sq=>let c:CommSq (u≫t) i p (v≫b):=⟨by rw[z1,<-a.w,<-z1,sq.w,z1]⟩
  ⟨⟨
   {l:=a.lift (v) c.lift c.fac_right.symm
    fac_left:=a.hom_ext (by simp[sq.w]) (by simp[c.fac_left])
    fac_right:=a.lift_fst _ _ _}⟩⟩⟩
lemma bz(n:lH):Subsingleton ((Δ[0]:mP).obj n):=⟨fun x y=>lu (kb (fun i=>mT (by
  exact(Nat.lt_one_iff.mp (Fin.is_lt _)).trans (Nat.lt_one_iff.mp (Fin.is_lt _)).symm)))⟩
lemma gJ{E E' X X':mP}{p':E'⟶X'}{t:E'⟶E}{b:X'⟶X}{p:E⟶X}(c:IsPullback p' t b p)[Fibration p]:Fibration p':=by
 refine(fibration_iff p').mpr ?_
 have a:=(fibration_iff p).mp inferInstance;rw[modelCategoryQuillen.fibrations_eq] at a ⊢;intro _ _ i d;have:zB i p:=a i d;exact dc c
lemma jq{A B C:mP}(p:A⟶B)(q:B⟶C)[Fibration p][Fibration q]:Fibration (p≫q):=by
 rw[fibration_iff];exact comp_mem _ p q ((fibration_iff p).mp inferInstance) ((fibration_iff q).mp inferInstance)
lemma e9{A B:mP}(p:A⟶B)[IsIso p]:Fibration p:=by
 rw[fibration_iff];exact of_isIso _ p
lemma cO{E B:mP}(p:E⟶B)[Fibration p][B.KanComplex]:E.KanComplex:=by
 change IsFibrant E;rw[isFibrant_iff,show terminal.from E=p≫terminal.from B from lW _ _];exact jq p (terminal.from B)
lemma it{X₁ X₀ X₂:mP}(p:X₁⟶X₀)(g:X₂⟶X₀)[Fibration p][X₂.KanComplex]:(y3 p g).KanComplex:=by
 have:Fibration (mq p g):=gJ (IsPullback.of_hasPullback p g).flip;exact cO (mq p g)
lemma cu(X Z:mP)[Z.KanComplex]:((ihom X).obj Z).KanComplex:=by
 have:Fibration ((ihom X).map (terminal.from Z)):=inferInstance;have:IsIso (terminal.from ((ihom X).obj ( ⊤_ mP))):=⟨curry (terminal.from _),aT (lW _ _),lW _ _⟩;have:Fibration (terminal.from ((ihom X).obj ( ⊤_ mP))):=e9 _;exact cO ((ihom X).map (terminal.from Z))
def aU{E B:mP}(p:E⟶B):Prop:=∀n:ℕ,zB (mO n).ι p
lemma dO{E B U V:mP}{p:E⟶B}(b:aU p)(i:U⟶V)[Mono i]:zB i p:=by
 have a:(monomorphisms mP).rlp p:=by{rw[SSet.rlp_monomorphisms];rintro _ _ _ ⟨n⟩;exact b n}
 exact a i inferInstance
lemma eZ{E E' X X':mP}{p':E'⟶X'}{t:E'⟶E}{b:X'⟶X}{p:E⟶X}(a:IsPullback p' t b p)(c:aU p):aU p':=fun n=>by
 have:=c n;exact dc a
lemma gk{E B:mP}(K:mP){p:E⟶B}(e:aU p):aU ((ihom K).map p):=fun n=>by
 have f:Mono (K◁(mO n).ι):=by{rw[kM];intro m;rw[lx];rintro⟨b,a⟩ ⟨xY,w6⟩ h;have c:b=xY:=mR Prod.fst h;have d:a=w6:=mw (mR Prod.snd h);subst c d;rfl}
 have:=dO e (K◁(mO n).ι);exact((ihom.adjunction K).hasLiftingProperty_iff (mO n).ι p).mp this
lemma cQ{A B:mP}{j:A⟶B}(d:anodyneExtensions j)(Z:mP)[Z.KanComplex]:aU ((pre j).app Z):=fun n=>by
 let a:=ks (zF) j (mO n).ι;let b:=ofIsTerminal internalHom j (terminal.from Z) terminalIsTerminal;have c:zB a.ι (terminal.from Z):=anodyneExtensions_pushoutObjObjι' a d _ ((fibration_iff (terminal.from Z)).mp inferInstance);exact(internalHomAdjunction₂.hasLiftingProperty_iff a b).mp c
def eB{X Y:mP}(f:X⟶Y):Δ[0]⟶(ihom X).obj Y:=isTerminalTensorUnit.from Δ[0]≫curry ((ρ_ X).hom≫f)
def gs{X Y:mP}(v:Δ[0]⟶(ihom X).obj Y):X⟶Y:=(ρ_ X).inv≫(X◁lp ( 𝟙_ mP))≫uncurry v
lemma gC{X Y:mP}(v:Δ[0]⟶(ihom X).obj Y):eB (gs v)=v:=aT (by
 dsimp[eB,gs];rw[lj,mm,Iso.hom_inv_id_assoc,<-whiskerLeft_comp_assoc];have:isTerminalTensorUnit.from Δ[0]≫lp ( 𝟙_ mP)=𝟙 Δ[0]:=kX _ _;rw[this,whiskerLeft_id,lU])
lemma fH{X Y:mP}(f:X⟶Y):gs (eB f)=f:=by
 dsimp[eB,gs];rw[lj,mm,<-whiskerLeft_comp_assoc];have:lp ( 𝟙_ mP)≫isTerminalTensorUnit.from Δ[0]=𝟙 ( 𝟙_ mP):=isTerminalTensorUnit.hom_ext _ _;rw[this,whiskerLeft_id,lU,Iso.inv_hom_id_assoc]
lemma i8{A B Z:mP}(f:A⟶B)(u:B⟶Z):eB u≫(pre f).app Z=eB (f≫u):=by
 dsimp[eB];rw[z1];refine mR (_≫·) (aT ?_)
 rw[uncurry_pre_app,mm,mm];simp
lemma d8{X:mP}:(ι₀:X⟶X⊗Δ[1])=(ρ_ X).inv≫(X◁(lp ( 𝟙_ mP)≫stdSimplex.δ (1:Fin 2))):=kt _ _ rfl
  (kc (fun⟨_⟩=>fun _=>lu (kb (fun _=>rfl))))
lemma dC{X:mP}:(ι₁:X⟶X⊗Δ[1])=(ρ_ X).inv≫(X◁(lp ( 𝟙_ mP)≫stdSimplex.δ (0:Fin 2))):=kt _ _ rfl
  (kc (fun⟨_⟩=>fun _=>lu (kb (fun _=>rfl))))
lemma bV{X Y:mP}(f g:X⟶Y):lq f g↔∃e:Δ[1]⟶(ihom X).obj Y,stdSimplex.δ (1:Fin 2)≫e=eB f∧stdSimplex.δ (0:Fin 2)≫e=eB g:=by
 constructor
 · rintro⟨H,a,b⟩;refine⟨curry H,?_,?_⟩
   · rw[<-gC (stdSimplex.δ (1:Fin 2)≫curry H)];refine mR eB ?_
     dsimp[gs];rw[lj,mm,<-whiskerLeft_comp_assoc,<-z1,<-d8,a]
   · rw[<-gC (stdSimplex.δ (0:Fin 2)≫curry H)];refine mR eB ?_
     dsimp[gs];rw[lj,mm,<-whiskerLeft_comp_assoc,<-z1,<-dC,b]
 · rintro⟨e,b,a⟩;refine⟨uncurry e,?_,?_⟩
   · rw[d8,z1,whiskerLeft_comp_assoc,<-lj,b];exact fH f
   · rw[dC,z1,whiskerLeft_comp_assoc,<-lj,a];exact fH g
lemma dz{X Y:mP}(f:X⟶Y):lq f f:=⟨kC X Δ[1]≫f,by simp,by simp⟩
lemma cw{X Y:mP}{f g:X⟶Y}(h:f=g):lq f g:=h▸dz f
lemma cf{X Y Z:mP}{f g:X⟶Y}(h:lq f g)(k:Y⟶Z):lq (f≫k) (g≫k):=
 let ⟨H,h0,h1⟩:=h
 ⟨H≫k,by rw[<-z1,h0],by rw[<-z1,h1]⟩
lemma aS{W X Y:mP}(k:W⟶X){f g:X⟶Y}(h:lq f g):lq (k≫f) (k≫g):=
 let ⟨H,h0,h1⟩:=h
 ⟨(k▷Δ[1])≫H,by simp[h0],by simp[h1]⟩
lemma bj{X Z:mP}[Z.KanComplex]{f g:X⟶Z}(h:lq f g):lq g f:=by
 have:((ihom X).obj Z).KanComplex:=cu X Z;rw[bV] at h ⊢;rcases h with⟨e,h1,h0⟩;let fn:(j:Fin 3)->j≠0->((Δ[1]:mP)⟶(ihom X).obj Z):=fun j _=>if j=1 then stdSimplex.σ (0:Fin 1)≫eB f else e
 have l:lD fn:=by
  rintro⟨a,m⟩ ⟨jv,hj3⟩ yR hi hj;change a<3 at m;change jv<3 at hj3;have:a≠0:=fun h=>yR (mT h);have:jv≠0:=fun h=>hi (mT h);have:a<jv:=hj;obtain⟨rfl,rfl⟩:a=1∧jv=2:=by omega
  dsimp[fn];have k:(stdSimplex.δ (1:Fin 2):Δ[0]⟶Δ[1])≫stdSimplex.σ (0:Fin 1)= 𝟙 Δ[0]:=stdSimplex.δ_comp_σ_succ (i:=(0:Fin 1));rw[reassoc_of% k];exact h1.symm
 obtain⟨n,c⟩:=l.exists_lift_of_kanComplex;refine⟨stdSimplex.δ (0:Fin 3)≫n,?_,?_⟩
 · have b:(stdSimplex.δ (1:Fin 2):Δ[0]⟶Δ[1])≫stdSimplex.δ (0:Fin 3)=stdSimplex.δ (0:Fin 2)≫stdSimplex.δ (2:Fin 3):=(stdSimplex.δ_comp_δ (i:=(0:Fin 2)) (j:=(1:Fin 2)) (mx _)).symm;rw[reassoc_of% b,c 2 (by simp)];simpa[fn] using h0
 · have b:(stdSimplex.δ (0:Fin 2):Δ[0]⟶Δ[1])≫stdSimplex.δ (0:Fin 3)=stdSimplex.δ (0:Fin 2)≫stdSimplex.δ (1:Fin 3):=(stdSimplex.δ_comp_δ (i:=(0:Fin 2)) (j:=(0:Fin 2)) (mU _)).symm;have d:(stdSimplex.δ (0:Fin 2):Δ[0]⟶Δ[1])≫stdSimplex.σ (0:Fin 1)= 𝟙 Δ[0]:=stdSimplex.δ_comp_σ_self (i:=(0:Fin 1));rw[reassoc_of% b,c 1 (by simp)];dsimp[fn];rw[reassoc_of% d]
lemma a9{X Z:mP}[Z.KanComplex]{f g k:X⟶Z}(h₁:lq f g)(h₂:lq g k):lq f k:=by
 have:((ihom X).obj Z).KanComplex:=cu X Z;rw[bV] at h₁ h₂ ⊢;rcases h₁ with⟨e₁,h1₁,yZ⟩;rcases h₂ with⟨vE,h1₂,x0⟩;let fn:(j:Fin 3)->j≠1->((Δ[1]:mP)⟶(ihom X).obj Z):=fun j _=>if j=0 then vE else e₁
 have d:lD fn:=by
  rintro⟨a,e⟩ ⟨jv,hj3⟩ yR hi hj;change a<3 at e;change jv<3 at hj3;have:a≠1:=fun h=>yR (mT h);have:jv≠1:=fun h=>hi (mT h);have:a<jv:=hj;obtain⟨rfl,rfl⟩:a=0∧jv=2:=by omega
  exact h1₂.trans yZ.symm
 obtain⟨l,c⟩:=d.exists_lift_of_kanComplex;refine⟨stdSimplex.δ (1:Fin 3)≫l,?_,?_⟩
 · have b:(stdSimplex.δ (1:Fin 2):Δ[0]⟶Δ[1])≫stdSimplex.δ (1:Fin 3)=stdSimplex.δ (1:Fin 2)≫stdSimplex.δ (2:Fin 3):=(stdSimplex.δ_comp_δ (i:=(1:Fin 2)) (j:=(1:Fin 2)) (mU _)).symm;rw[reassoc_of% b,c 2 (by simp)];simpa[fn] using h1₁
 · have b:(stdSimplex.δ (0:Fin 2):Δ[0]⟶Δ[1])≫stdSimplex.δ (1:Fin 3)=stdSimplex.δ (0:Fin 2)≫stdSimplex.δ (0:Fin 3):=stdSimplex.δ_comp_δ (i:=(0:Fin 2)) (j:=(0:Fin 2)) (mU _);rw[reassoc_of% b,c 0 (by simp)];simpa[fn] using x0
lemma i4{n:lH}(s:(mO 1).obj n)(i:Fin (n.unop.len+1)):(j7 (mN s.1)) i=(j7 (mN s.1)) 0:=by
 by_contra a
 apply s.2;intro k;have d:((j7 (mN s.1)) i).1<2:=((j7 (mN s.1)) i).2;have c:((j7 (mN s.1)) 0).1<2:=((j7 (mN s.1)) 0).2;have b:((j7 (mN s.1)) i).1≠ ((j7 (mN s.1)) 0).1:=fun h=>a (mT h)
 have hk:k.1=((j7 (mN s.1)) i).1∨k.1=((j7 (mN s.1)) 0).1:=by{have:k.1<2:=k.2;omega}
 rcases hk with hk|hk
 · exact⟨i,mT hk.symm⟩
 · exact⟨0,mT hk.symm⟩
lemma fD{Y:mP}(a b:Δ[0]⟶Y):∃u:(mO 1:mP)⟶Y,boundary.ι (1:Fin 2)≫u=a∧boundary.ι (0:Fin 2)≫u=b:=by
 let c:∀n:lH,(Δ[0]:mP).obj n:=fun n=>mj (k7 n.unop ⦋0⦌ 0);let u:(mO 1:mP)⟶Y:=
  {app:=fun n=>ml fun s=>if(j7 (mN s.1)) 0=0 then a.app n (c n)
    else b.app n (c n)
   naturality:=fun n l d=>kQ _ _ fun s=>by
    have e:=i4 s (j7 d.unop 0);have i:(j7 (mN (((mO 1:mP).map d s).1))) 0=(j7 (mN s.1)) (j7 d.unop 0):=rfl;have h:(Δ[0]:mP).map d (c n)=c l:=(bz l).elim _ _;dsimp;rw[i,e];split_ifs
    · rw[<-h]
      exact kL (a.naturality d) (c n)
    · rw[<-h]
      exact kL (b.naturality d) (c n)}
 refine⟨u,?_,?_⟩
 · refine kc (fun n x=>?_)
   have g:x=c n:=(bz n).elim _ _;have e:(j7 (mN ((boundary.ι (1:Fin 2)).app n x).1)) 0=0:=by{have:((boundary.ι (1:Fin 2)).app n x).1=(stdSimplex.δ (1:Fin 2)).app n x:=mR (fun f:Δ[0]⟶Δ[1]=>f.app n x) (boundary.ι_ι (1:Fin 2));rw[this,g];rfl}
   dsimp[u];rw[zM e,g]
 · refine kc (fun n x=>?_)
   have g:x=c n:=(bz n).elim _ _;have e:(j7 (mN ((boundary.ι (0:Fin 2)).app n x).1)) 0=1:=by{have:((boundary.ι (0:Fin 2)).app n x).1=(stdSimplex.δ (0:Fin 2)).app n x:=mR (fun f:Δ[0]⟶Δ[1]=>f.app n x) (boundary.ι_ι (0:Fin 2));rw[this,g];rfl}
   dsimp[u];rw[zN (by rw[e];omega),g]
lemma bI{A B:mP}(f:A⟶B)(p:∀(Z:mP)[Z.KanComplex],aU ((pre f).app Z)):lo f:=fun Z q=>by
 have j:=p Z;refine⟨fun g=>?_,fun l m h=>?_⟩
 · have:=j 0;let k:(mO 0:mP)⟶(ihom B).obj Z:=(eqToIso (mR Subcomplex.toSSet SSet.boundary_zero)).hom≫Subcomplex.isInitialBot.to _;have a:CommSq k (mO 0).ι ((pre f).app Z) (eB g):=⟨boundary.hom_ext₀⟩;refine⟨gs a.lift,cw ?_⟩
   rw[<-fH (f≫gs a.lift),<-i8,gC,a.fac_right,fH]
 · obtain⟨e,o,n⟩:=(bV _ _).mp h;obtain⟨u,d,c⟩:=fD (eB l) (eB m);have:=j 1;have b:CommSq u (mO 1).ι ((pre f).app Z) e:=by
    refine⟨boundary.hom_ext fun i=>?_⟩
    fin_cases i
    · change boundary.ι (0:Fin 2)≫u≫(pre f).app Z=boundary.ι (0:Fin 2)≫(mO 1).ι≫e;rw[<-z1,c,i8,<-n,<-boundary.ι_ι_assoc]
    · change boundary.ι (1:Fin 2)≫u≫(pre f).app Z=boundary.ι (1:Fin 2)≫(mO 1).ι≫e;rw[<-z1,d,i8,<-o,<-boundary.ι_ι_assoc]
   exact(bV _ _).mpr ⟨b.lift,by rw[<-boundary.ι_ι (1:Fin 2),z1,b.fac_left,d],by rw[<-boundary.ι_ι (0:Fin 2),z1,b.fac_left,c]⟩
lemma bm(X:mP):lo (𝟙 X):=fun _ _=>⟨fun g=>⟨g,by simpa using dz g⟩,fun _ _ h=>by simpa using h⟩
lemma aO{X Y:mP}(f:X⟶Y)[IsIso f]:lo f:=fun _ _=>⟨fun g=>⟨inv f≫g,by simpa using dz g⟩,fun _ _ h=>by simpa using aS (inv f) h⟩
lemma aZ{X Y W:mP}{f:X⟶Y}{g:Y⟶W}(d:lo f)(e:lo g):lo (f≫g):=fun Z a=>by
 refine⟨fun u=>?_,fun b c h=>?_⟩
 · obtain⟨v,i⟩:=(d Z a).1 u;obtain⟨w,j⟩:=(e Z a).1 v;exact⟨w,a9 (by simpa using aS f j) i⟩
 · exact(e Z a).2 b c ((d Z a).2 (g≫b) (g≫c) (by simpa using h))
lemma cm{X Y W:mP}{f:X⟶Y}{g:Y⟶W}(e:lo f)(b:lo (f≫g)):lo g:=fun Z a=>
 ⟨fun v=>let ⟨w,hw⟩:=(b Z a).1 (f≫v)
  ⟨w,(e Z a).2 (g≫w) v (by simpa using hw)⟩,fun c d h=>(b Z a).2 c d (by simpa using aS f h)⟩
lemma bh{X Y W:mP}{f:X⟶Y}{g:Y⟶W}(j:lo g)(i:lo (f≫g)):lo f:=fun Z a=>by
 refine⟨fun u=>let ⟨w,hw⟩:=(i Z a).1 u;⟨g≫w,by simpa using hw⟩,fun k l h=>?_⟩
 obtain⟨d,b⟩:=(j Z a).1 k;obtain⟨e,c⟩:=(j Z a).1 l;have m:lq ((f≫g)≫d) ((f≫g)≫e):=a9 (by simpa using aS f b)
  (a9 h
   (bj (by simpa using aS f c)))
 exact a9 (bj b) (a9 (aS g ((i Z a).2 d e m)) c)
lemma b8{X Y:mP}(f:X⟶Y)(g:Y⟶X)(d:lq (f≫g) (𝟙 X))(a:lq (g≫f) (𝟙 Y)):lo f:=fun Z e=>⟨fun u=>⟨g≫u,by simpa using cf d u⟩,fun b c h=>a9
  (bj (by simpa using cf a b))
  (a9 (by simpa using aS g h)
   (by simpa using cf a c))⟩
lemma fN{X Y:mP}{f:X⟶Y}[X.KanComplex][Y.KanComplex](a:lo f):∃g:Y⟶X,lq (f≫g) (𝟙 X)∧lq (g≫f) (𝟙 Y):=by
 obtain⟨g,b⟩:=(a X inferInstance).1 (𝟙 X);exact⟨g,b,(a Y inferInstance).2 (g≫f) (𝟙 Y)
  (by simpa[z1] using cf b f)⟩
lemma co{E B:mP}{p:E⟶B}(g:aU p):lo p:=by
 have:=dO g (initial.to B);have f:CommSq (initial.to E) (initial.to B) p (𝟙 B):=⟨initial.hom_ext _ _⟩;let s:B⟶E:=f.lift;have c:s≫p=𝟙 B:=f.fac_right;obtain⟨u,e,d⟩:=fD (eB (p≫s)) (eB (𝟙 E));have:=gk E g 1;have b:∀w:E⟶E,eB w≫(ihom E).map p=eB (w≫p):=fun w=>by{dsimp[eB];rw[z1,<-curry_natural_right,z1]}
 have a:CommSq u (mO 1).ι ((ihom E).map p) (curry (kC E Δ[1]≫p)):=by
  refine⟨boundary.hom_ext fun i=>?_⟩
  have h:boundary.ι (0:Fin 2)≫u≫(ihom E).map p=boundary.ι (0:Fin 2)≫(mO 1).ι≫curry (kC E Δ[1]≫p):=by
   rw[<-z1,d,b,lU,boundary.ι_ι_assoc];refine aT ?_
   dsimp[eB];rw[lj,lj,mm,mm];rfl
  have j:boundary.ι (1:Fin 2)≫u≫(ihom E).map p=boundary.ι (1:Fin 2)≫(mO 1).ι≫curry (kC E Δ[1]≫p):=by
   rw[<-z1,e,b,z1,c,lV,boundary.ι_ι_assoc];refine aT ?_
   dsimp[eB];rw[lj,lj,mm,mm];rfl
  fin_cases i
  · exact h
  · exact j
 refine b8 p s ((bV _ _).mpr ⟨a.lift,?_,?_⟩) (cw c)
 · rw[<-boundary.ι_ι (1:Fin 2),z1,a.fac_left,e]
 · rw[<-boundary.ι_ι (0:Fin 2),z1,a.fac_left,d]
lemma dA{X Y:mP}{f:X⟶Y}(a:anodyneExtensions f):lo f:=bI f
  (fun Z _=>cQ a Z)
lemma fO:face.{0} ({(0:Fin 2)}:Finset (Fin 2))=Λ[1,(0:Fin 2)]:=by
 rw[horn_eq_iSup];refine mD ?_ (iSup_le fun j=>?_)
 · exact zH (zA (mR face (Finset.ext fun x=>by fin_cases x<;>simp)))
    (le_iSup (fun j:({(0:Fin 2)} ᶜ:Set (Fin 2))=>face {j.1} ᶜ)
     ⟨1,by simp⟩)
 · rcases j with⟨j,hj⟩
   fin_cases j
   · exact mG (hj (Set.mem_singleton 0))
   · exact zA (mR face (Finset.ext fun x=>by fin_cases x<;>simp))
lemma gz:anodyneExtensions.{0} (stdSimplex.δ (1:Fin 2):Δ[0]⟶Δ[1]):=by
 have b:face.{0} ({(1:Fin 2)} ᶜ:Finset (Fin 2))=Λ[1,(0:Fin 2)]:=(mR face (Finset.ext fun x=>by fin_cases x<;>simp)).trans fO
 let j:(Δ[0]:mP)⟶(Λ[1,(0:Fin 2)]:mP):=
  {app:=fun n=>ml fun x=>⟨(stdSimplex.δ (1:Fin 2)).app n x,by
    rw[<-b,mem_face_iff];intro a;have l:((j7 (mN x)) a).1<1:=((j7 (mN x)) a).2
    have e:(j7 (mN x)) a=0:=mT (by
     change((j7 (mN x)) a).1=0;omega)
    change(succAbove (1:Fin 2) ((j7 (mN x)) a))∈_;rw[e]
    simp⟩
   naturality:=fun _ _ _=>rfl}
 have:IsIso j:=⟨
  {app:=fun n=>ml fun _=>mj (k7 n.unop ⦋0⦌ 0)
   naturality:=fun _ _ _=>kQ _ _ fun _=>(bz _).elim _ _},kc (fun n _=>(bz n).elim _ _),kc (fun n y=>mw
     (lu (kb (fun i=>by
      have d:y.1∈(face.{0} ({(1:Fin 2)} ᶜ)).obj n:=by{rw[b];exact y.2}
      rw[mem_face_iff] at d;have c:=d i;simp only[Finset.mem_compl,Finset.mem_singleton] at c;have h:((j7 (mN y.1)) i).1<2:=((j7 (mN y.1)) i).2;have k:((j7 (mN y.1)) i).1≠1:=fun g=>c (mT g);have f:((j7 (mN y.1)) i).1=0:=by omega
      exact mT f.symm))))⟩
 exact comp_mem anodyneExtensions.{0} j Λ[1,(0:Fin 2)].ι (anodyneExtensions.of_isIso j) (anodyneExtensions.horn_ι.{0} (n:=1) (0:Fin 2))
lemma jz(X:mP):anodyneExtensions (ι₀:X⟶X⊗Δ[1]):=by
 have:IsIso (lp ( 𝟙_ mP)):=⟨isTerminalTensorUnit.from Δ[0],isTerminalTensorUnit.hom_ext _ _,kX _ _⟩;rw[d8];exact comp_mem _ _ _ (anodyneExtensions.of_isIso _) ((comp_mem _ _ _ (anodyneExtensions.of_isIso _) gz).whiskerLeft X)
lemma dS{E B:mP}(p:E⟶B)[Fibration p][E.KanComplex][B.KanComplex](hp:lo p):aU p:=by
 obtain⟨t,hpt,⟨vF,hH0₀,hH0₁⟩⟩:=fN hp;have:zB (ι₀:B⟶B⊗Δ[1]) p:=jz B p ((fibration_iff p).mp inferInstance);have C:CommSq t ι₀ p vF:=⟨hH0₀.symm⟩;let s:B⟶E:=ι₁≫C.lift;have z:s≫p=𝟙 B:=by rw[z1,C.fac_right,hH0₁]
 obtain⟨w7,hH₁0,hH₁1⟩:lq (p≫s) (𝟙 E):=a9 (bj (aS p ⟨C.lift,C.fac_left,rfl⟩)) hpt;let M:E⊗(Δ[1]⊗Δ[1])⟶B:=(α_ E Δ[1] Δ[1]).inv≫(w7▷Δ[1])≫w7≫p;have d:∀{k}{u v:(Δ[k]:mP)⟶Δ[1]},(∀c,(j7 (mN (lR u))) c=(j7 (mN (lR v))) c)->u=v:=fun h=>kK (lu (kb (h)));let A:∀f:Fin 3->Fin 2,(f 0≤f 1∧f 1≤f 2)->(Δ[2]⟶Δ[1]):=fun f ⟨a,b⟩=>zG (k3 ⟨f,fun i j h=>by fin_cases i<;>fin_cases j<;>first|exact z9|exact a|exact b|exact zH a b|exact mW h (by simp)⟩)
 let e:Δ[2]⟶Δ[1]⊗Δ[1]:=kA (A ![0,0,1] ⟨z9,mx _⟩) (A ![0,1,1] ⟨mx _,z9⟩);let g:Δ[2]⟶Δ[1]⊗Δ[1]:=kA (A ![0,1,1] ⟨mx _,z9⟩) (A ![0,0,1] ⟨z9,mx _⟩);have T:∀{k}(X:mP) (u:(Δ[k]:mP)⟶Δ[1]) (r:Fin 2),(∀c,(j7 (mN (lR u))) c=r)->(X◁u)=kC X Δ[k]≫(if r=0 then ι₀ else ι₁):=fun X u r hr=>by{have hu:=d (u:=u) (v:=mF (stdSimplex.obj₀Equiv.symm r)) hr;subst hu;fin_cases r<;>exact kt _ _ rfl rfl}
 have Q:∀(q:Δ[1]⟶Δ[1]⊗Δ[1])(r:Fin 2),(∀c,(j7 (mN (lR (q≫kC _ _)))) c=r)->(∀c,(j7 (mN (lR (q≫kD _ _)))) c=c)->(E◁q)≫(α_ E Δ[1] Δ[1]).inv=((if r=0 then ι₀ else ι₁)▷Δ[1]):=fun q r N O=>by
  have L:=d (v:=𝟙 Δ[1]) O;have J:=d (v:=mF (stdSimplex.obj₀Equiv.symm r)) N;fin_cases r<;>exact kt _ _
   (kt _ _ rfl (kc (fun n x=>mR (fun f:Δ[1]⟶Δ[1]=>f.app n x.2) J)))
   (kc (fun n x=>mR (fun f:Δ[1]⟶Δ[1]=>f.app n x.2) L))
 have R:∀(q:Δ[1]⟶Δ[1]⊗Δ[1])(r:Fin 2),(∀c,(j7 (mN (lR (q≫kC _ _)))) c=c)->(∀c,(j7 (mN (lR (q≫kD _ _)))) c=r)->(E◁q)≫(α_ E Δ[1] Δ[1]).inv≫(w7▷Δ[1])=w7≫(if r=0 then ι₀ else ι₁):=fun q r N O=>by
  have J:=d (v:=𝟙 Δ[1]) N;have L:=d (v:=mF (stdSimplex.obj₀Equiv.symm r)) O;have hf:(E◁q)≫(α_ E Δ[1] Δ[1]).inv≫kC _ _=𝟙 _:=kt _ _ rfl (kc (fun n x=>mR (fun f:Δ[1]⟶Δ[1]=>f.app n x.2) J));fin_cases r<;>exact kt _ _ (by simpa using hf=≫w7)
   (kc (fun n x=>mR (fun f:Δ[1]⟶Δ[1]=>f.app n x.2) L))
 have W:(E◁(stdSimplex.δ (2:Fin 3)≫e))≫M=(p▷Δ[1])≫(s▷Δ[1])≫w7≫p:=by{rw[show M=_ from rfl,reassoc_of% Q _ 0 (fun c=>by fin_cases c<;>rfl) (fun c=>by fin_cases c<;>rfl)];simp only[if_true];rw[<-comp_whiskerRight_assoc,hH₁0,comp_whiskerRight_assoc]}
 have Y:(E◁(stdSimplex.δ (0:Fin 3)≫g))≫M=w7≫p:=by{rw[show M=_ from rfl,reassoc_of% Q _ 1 (fun c=>by fin_cases c<;>rfl) (fun c=>by fin_cases c<;>rfl),zN (by decide),<-comp_whiskerRight_assoc,hH₁1,id_whiskerRight,lU]}
 have Z:(E◁(stdSimplex.δ (2:Fin 3)≫g))≫M=w7≫p:=by{have m:=R (stdSimplex.δ 2≫g) 0 (fun c=>by fin_cases c<;>rfl) (fun c=>by fin_cases c<;>rfl);rw[zM rfl] at m;dsimp only[M];rw[<-z1 _ (w7▷Δ[1]),<-ma (E◁_),m,ma,<-ma ι₀,hH₁0,ma,z,lV]}
 have V:(E◁(stdSimplex.δ (0:Fin 3)≫e))≫M=w7≫p:=by{have m:=R (stdSimplex.δ 0≫e) 1 (fun c=>by fin_cases c<;>rfl) (fun c=>by fin_cases c<;>rfl);rw[zN (by decide)] at m;dsimp only[M];rw[<-z1 _ (w7▷Δ[1]),<-ma (E◁_),m,ma,reassoc_of% hH₁1]}
 have:((ihom E).obj B).KanComplex:=cu E B;let f3:∀j:Fin 4,j≠3->((Δ[2]:mP)⟶(ihom E).obj B):=fun j _=>if j=0 then stdSimplex.σ (0:Fin 2)≫curry (w7≫p) else if j=1 then curry ((E◁g)≫M) else curry ((E◁e)≫M)
 have bL:lD f3:=fun i j P o G=>by
  fin_cases i<;>fin_cases j<;>try (first|exact mW G (by decide)|exact mW rfl P|exact mW rfl o)
  · dsimp[f3];rw[show stdSimplex.δ (0:Fin 3)=stdSimplex.δ (Fin.castSucc (0:Fin 2)) from rfl,reassoc_of% (stdSimplex.δ_comp_σ_self (i:=(0:Fin 2))),<-curry_natural_left,<-whiskerLeft_comp_assoc];exact mR curry Y.symm
  · dsimp[f3];change stdSimplex.δ (1:Fin 3)≫stdSimplex.σ (0:Fin 2)≫_=stdSimplex.δ (0:Fin 3)≫_;rw[show stdSimplex.δ (1:Fin 3)=stdSimplex.δ (Fin.succ (0:Fin 2)) from rfl,reassoc_of% (stdSimplex.δ_comp_σ_succ (i:=(0:Fin 2))),<-curry_natural_left,<-whiskerLeft_comp_assoc];exact mR curry V.symm
  · dsimp[f3];change stdSimplex.δ (1:Fin 3)≫_=stdSimplex.δ (1:Fin 3)≫_;rw[<-curry_natural_left,<-curry_natural_left,<-whiskerLeft_comp_assoc,<-whiskerLeft_comp_assoc,show stdSimplex.δ (1:Fin 3)≫g=stdSimplex.δ 1≫e from kt _ _ (d fun c=>by fin_cases c<;>rfl) (d fun c=>by fin_cases c<;>rfl)]
 obtain⟨ω,b1⟩:=bL.exists_lift_of_kanComplex;let K:E⊗Δ[2]⟶B:=uncurry (stdSimplex.δ (3:Fin 4)≫ω);have F:∀i:Fin 3,(E◁stdSimplex.δ i)≫K=uncurry (stdSimplex.δ (2:Fin 3)≫f3 i.castSucc (Fin.castSucc_ne_last i)):=fun i=>by{dsimp[K];rw[<-lj,show(3:Fin 4)=(2:Fin 3).succ from rfl,reassoc_of% (stdSimplex.δ_comp_δ (n:=1) (i:=i) (j:=(2:Fin 3)) (my i)),b1 i.castSucc (Fin.castSucc_ne_last i)]}
 have bs:(E◁stdSimplex.δ (2:Fin 3))≫K=(p▷Δ[1])≫(s▷Δ[1])≫w7≫p:=by{rw[F 2];dsimp[f3];rw[lj,mm,<-whiskerLeft_comp_assoc,W]}
 have bd:(E◁stdSimplex.δ (1:Fin 3))≫K=w7≫p:=by{rw[F 1];dsimp[f3];rw[lj,mm,<-whiskerLeft_comp_assoc,Z]}
 have a2:(E◁stdSimplex.δ (0:Fin 3))≫K=kC E Δ[1]≫p:=by{rw[F 0];dsimp[f3];rw[<-z1,lj,mm,T E _ 0 (fun c=>by fin_cases c<;>rfl),zM rfl,z1,<-z1 ι₀,hH₁0,z1,z,lV]}
 let f2E:∀j:Fin 3,j≠0->((Δ[1]:mP)⟶(ihom E).obj E):=fun j _=>if j=1 then curry w7 else curry ((p▷Δ[1])≫(s▷Δ[1])≫w7)
 have ak:lD f2E:=fun i j P o G=>by
  fin_cases i<;>fin_cases j<;>try (first|exact mW G (by decide)|exact mW rfl P|exact mW rfl o)
  refine aT ?_;dsimp[f2E];change _=uncurry (stdSimplex.δ (1:Fin 2)≫_)
  simp only[uncurry_natural_left,uncurry_curry,T E (stdSimplex.δ (1:Fin 2)) 0 (fun c=>by fin_cases c;rfl),↓reduceIte,z1,hH₁0,<-comp_whiskerRight_assoc,ι₀_comp_assoc,reassoc_of% z]
 have:zB Λ[2,(0:Fin 3)].ι ((ihom E).map p):=anodyneExtensions.horn_ι (n:=2) 0 _ ((fibration_iff _).mp inferInstance);obtain⟨ai,S,U⟩:=ak.exists_lift ((ihom E).map p) (curry K) fun j o=>by
  fin_cases j; · exact mW rfl o
  · dsimp[f2E];rw[<-curry_natural_right,<-bd,curry_natural_left]
  · dsimp[f2E];rw[<-curry_natural_right,z1,z1,<-bs,curry_natural_left]
 let H:E⊗Δ[1]⟶E:=uncurry (stdSimplex.δ (0:Fin 3)≫ai);have a1:H≫p=kC E Δ[1]≫p:=by{dsimp[H];rw[<-uncurry_natural_right,z1,U,lj,mm,a2]}
 have ar:ι₀≫H=p≫s:=by{dsimp[H];rw[d8,z1,whiskerLeft_comp_assoc,<-lj,reassoc_of% (show stdSimplex.δ (1:Fin 2)≫stdSimplex.δ (0:Fin 3)=stdSimplex.δ (0:Fin 2)≫stdSimplex.δ (2:Fin 3) from (stdSimplex.δ_comp_δ (n:=0) (i:=(0:Fin 2)) (j:=(1:Fin 2)) (mx _)).symm),S 2 (by decide)];dsimp[f2E];rw[lj,mm,<-whiskerLeft_comp_assoc,<-z1,<-dC,ι₁_comp_assoc,ι₁_comp_assoc,hH₁1,lV]}
 have a0:ι₁≫H=𝟙 E:=by{dsimp[H];rw[dC,z1,whiskerLeft_comp_assoc,<-lj,reassoc_of% (show stdSimplex.δ (0:Fin 2)≫stdSimplex.δ (0:Fin 3)=stdSimplex.δ (0:Fin 2)≫stdSimplex.δ (1:Fin 3) from (stdSimplex.δ_comp_δ (n:=0) (i:=(0:Fin 2)) (j:=(0:Fin 2)) z9).symm),S 1 (by decide)];dsimp[f2E];rw[lj,mm,<-whiskerLeft_comp_assoc,<-z1,<-dC,hH₁1]}
 intro n;refine⟨fun{u v} sq=>⟨⟨?_⟩⟩⟩;let UP:=(mO n).unionProd Λ[1,(0:Fin 2)];have:zB UP.ι p:=anodyneExtensions_unionProd_ι _ _ (anodyneExtensions.horn_ι 0) p ((fibration_iff p).mp inferInstance);let I:=Subcomplex.unionProd.isPushout (mO n) Λ[1,(0:Fin 2)];have b0:((mO n:mP)◁Λ[1,(0:Fin 2)].ι)=kC _ _≫ι₀:=kt _ _ rfl (kc (fun _=>fun⟨_,y,hy⟩=>lu (kb (fun a=>Finset.mem_singleton.mp (by have h:=fO▸hy;rw[mem_face_iff] at h;exact h a)))))
 have D:CommSq (I.desc (kC _ _≫v≫s) ((u▷Δ[1])≫H) (by rw[reassoc_of% b0,ι₀_comp_assoc,ar,<-z1 u,sq.w,z1,whiskerRight_fst_assoc]))
  UP.ι p (kC Δ[n] Δ[1]≫v):=⟨I.hom_ext (by simp[z,UP]) (by simp[a1,sq.w,UP])⟩
 exact{l:=ι₁≫D.lift,fac_left:=by rw[<-ι₁_comp_assoc,<-Subcomplex.unionProd.ι₂_ι (mO n) Λ[1,(0:Fin 2)],ma,D.fac_left,I.inr_desc,ι₁_comp_assoc,a0,lV],fac_right:=by rw[z1,D.fac_right,ι₁_fst_assoc]}
lemma gG{A B:mP}{f:A⟶B}(s:lo f)(Z:mP)[Z.KanComplex]:lo ((pre f).app Z):=by
 have q:∀K:mP,(∀g:K⟶(ihom A).obj Z,∃h:K⟶(ihom B).obj Z,lq (h≫(pre f).app Z) g)∧(∀e i:K⟶(ihom B).obj Z,lq (e≫(pre f).app Z) (i≫(pre f).app Z)->lq e i):=fun K=>by
  have r:((ihom K).obj Z).KanComplex:=cu K Z;let a:∀X:mP,(K⟶(ihom X).obj Z)->(X⟶(ihom K).obj Z):=fun X u=>curry ((β_ K X).hom≫uncurry u);let b:∀X:mP,(X⟶(ihom K).obj Z)->(K⟶(ihom X).obj Z):=fun X v=>curry ((β_ X K).hom≫uncurry v)
  have j:∀(X:mP) (u:K⟶(ihom X).obj Z),b X (a X u)=u:=fun _ _=>aT (by
   dsimp[a,b];rw[mm,mm,ku])
  have C:∀(X:mP) (v:X⟶(ihom K).obj Z),a X (b X v)=v:=fun _ _=>aT (by
   dsimp[a,b];rw[mm,mm,ku])
  have k:∀h:K⟶(ihom B).obj Z,a A (h≫(pre f).app Z)=f≫a B h:=fun h=>aT (by
   dsimp[a];rw[mm,uncurry_pre_app,lj,mm];have:(β_ K A).hom≫(f▷K)=(K◁f)≫(β_ K B).hom:=rfl;rw[reassoc_of% this])
  have z:∀{X:mP} (l m:K⟶(ihom X).obj Z),lq l m->lq (a X l) (a X m):=by
   rintro X l m ⟨H,h0,d⟩;let c:K⊗(X⊗Δ[1])⟶X⊗(K⊗Δ[1]):=(α_ K X Δ[1]).inv≫((β_ K X).hom▷Δ[1])≫(α_ X K Δ[1]).hom;refine⟨curry (c≫uncurry H),?_,?_⟩
   · refine aT ?_
     rw[lj,mm];have:(K◁(ι₀:X⟶X⊗Δ[1]))≫c=(β_ K X).hom≫(X◁ι₀):=kt _ _ rfl (kt _ _ rfl rfl);rw[reassoc_of% this,<-lj,h0];dsimp[a];rw[mm]
   · refine aT ?_
     rw[lj,mm];have:(K◁(ι₁:X⟶X⊗Δ[1]))≫c=(β_ K X).hom≫(X◁ι₁):=kt _ _ rfl (kt _ _ rfl rfl);rw[reassoc_of% this,<-lj,d];dsimp[a];rw[mm]
  have p:∀{X:mP} (n o:X⟶(ihom K).obj Z),lq n o->lq (b X n) (b X o):=by
   rintro X n o ⟨H,h0,d⟩;let c:X⊗(K⊗Δ[1])⟶K⊗(X⊗Δ[1]):=(α_ X K Δ[1]).inv≫((β_ X K).hom▷Δ[1])≫(α_ K X Δ[1]).hom;refine⟨curry (c≫uncurry H),?_,?_⟩
   · refine aT ?_
     rw[lj,mm];have:(X◁(ι₀:K⟶K⊗Δ[1]))≫c=(β_ X K).hom≫(K◁ι₀):=kt _ _ rfl (kt _ _ rfl rfl);rw[reassoc_of% this,<-lj,h0];dsimp[b];rw[mm]
   · refine aT ?_
     rw[lj,mm];have:(X◁(ι₁:K⟶K⊗Δ[1]))≫c=(β_ X K).hom≫(K◁ι₁):=kt _ _ rfl (kt _ _ rfl rfl);rw[reassoc_of% this,<-lj,d];dsimp[b];rw[mm]
  refine⟨fun g=>?_,fun e i h=>?_⟩
  · obtain⟨w,y⟩:=(s _ r).1 (a A g);rw[<-C B w,<-k (b B w)] at y;have d:=p _ _ y;rw[j A (b B w≫(pre f).app Z),j A g] at d;exact⟨b B w,d⟩
  · have d:=(s _ r).2 _ _ (by
     have:=z _ _ h;rwa[k e,k i] at this)
    have E:=p _ _ d;rwa[j B e,j B i] at E
 obtain⟨t,x⟩:=(q ((ihom A).obj Z)).1 (𝟙 _);have D:=(q ((ihom B).obj Z)).2 ((pre f).app Z≫t) (𝟙 _) (by simpa[z1] using aS ((pre f).app Z) x);exact b8 _ t D x
lemma f5{A₀ A₁ A₂ R:mP}{i:A₀⟶A₁}{g:A₀⟶A₂}{inl:A₁⟶R}{inr:A₂⟶R}(b:mJ i g inl inr)(Z:mP):IsPullback ((pre inl).app Z) ((pre inr).app Z) ((pre i).app Z) ((pre g).app Z):=⟨⟨by
  simp[<-NatTrans.comp_app,<-pre_map,b.w]⟩,⟨PullbackCone.IsLimit.mk _
  (fun s=>let a:mJ (i▷s.pt) (g▷s.pt) (inl▷s.pt) (inr▷s.pt):=b.map (z7 s.pt)
   curry (a.desc (uncurry s.fst)
    (uncurry s.snd) (by
     simpa[uncurry_pre_app] using mR uncurry s.condition)))
  (fun s=>aT (by
   rw[uncurry_pre_app,mm];exact(b.map (z7 s.pt)).inl_desc _ _ _))
  (fun s=>aT (by
   rw[uncurry_pre_app,mm];exact(b.map (z7 s.pt)).inr_desc _ _ _))
  (fun s m d e=>aT (by
   let a:mJ (i▷s.pt) (g▷s.pt) (inl▷s.pt) (inr▷s.pt):=b.map (z7 s.pt)
   have c:(i▷s.pt)≫uncurry s.fst=(g▷s.pt)≫uncurry s.snd:=by{simpa[uncurry_pre_app] using mR uncurry s.condition}
   rw[mm];exact a.hom_ext (by
    have f:(inl▷s.pt)≫uncurry m=uncurry s.fst:=by{simpa[uncurry_pre_app] using mR uncurry d}
    exact f.trans (a.inl_desc _ _ c).symm)
    (by
     have h:(inr▷s.pt)≫uncurry m=uncurry s.snd:=by{simpa[uncurry_pre_app] using mR uncurry e}
     exact h.trans (a.inr_desc _ _ c).symm)))⟩⟩
lemma ey{A B:mP}{f:A⟶B}[Mono f](a:lo f)(Z:mP)[Z.KanComplex]:aU ((pre f).app Z):=by
 have:((ihom B).obj Z).KanComplex:=cu B Z;have:((ihom A).obj Z).KanComplex:=cu A Z;exact dS _ (gG a Z)
lemma bk{A B C D:mP}{f:A⟶B}{g:A⟶C}{inl:B⟶D}{inr:C⟶D}(a:mJ f g inl inr)[Mono f](b:lo f):lo inr:=bI inr fun Z _=>eZ (f5 a Z).flip
  (ey b Z)
lemma gw{A₀ A₁ B₀ B₁:mP}{d:A₀⟶A₁}{i:A₀⟶B₀}{k:A₁⟶B₁}{l:B₀⟶B₁}[Mono k][Mono l](h:d≫k=i≫l)(t:∀n (a:A₁.obj n) (b:B₀.obj n),k.app n a=l.app n b->∃c:A₀.obj n,d.app n c=a∧i.app n c=b):Mono (desc k l h):=by
 let u:=desc k l h;rw[kM];intro n;rw[lx];have v:=(lx (k.app n)).mp ((kM k).mp ‹ _ › n);have A:=(lx (l.app n)).mp ((kM l).mp ‹ _ › n);have o:∀a,u.app n ((pushout.inl d i).app n a)=k.app n a:=(kd (inl_desc k l h) n);have q:∀b,u.app n ((pushout.inr d i).app n b)=l.app n b:=(kd (inr_desc k l h) n);have s:∀a b,k.app n a=l.app n b->(pushout.inl d i).app n a=(pushout.inr d i).app n b:=fun a b e=>by{obtain⟨c,rfl,rfl⟩:=t n a b e;exact(kd (z4 (f:=d) (g:=i)) n) c}
 have r:∀z:(y4 d i).obj n,(∃a,(pushout.inl d i).app n a=z)∨(∃b,(pushout.inr d i).app n b=z):=fun z=>by
  obtain⟨j,x,rfl⟩:=kp (ld ((evaluation _ _).obj n) (lC (span d i))) (z:(colimit (span d i)).obj n);cases j with
  | none=>exact mX ⟨d.app n x,(kd (colimit.w (span d i) WalkingSpan.Hom.fst) n) x⟩
  | some p=>cases p;exacts[mX ⟨x,rfl⟩,mY ⟨x,rfl⟩]
 intro x y m;rcases r x with⟨a,rfl⟩|⟨b,rfl⟩<;>rcases r y with⟨a',rfl⟩|⟨b',rfl⟩
 · exact mR _ (v (kk (o a) (m.trans (o a'))))
 · exact s a b' (kk (o a) (m.trans (q b')))
 · exact(s a' b (kk (o a') (kk m (q b)))).symm
 · exact mR _ (A (kk (q b) (m.trans (q b'))))
lemma cM{A₀ A₁ A₂ P B₀ B₁ B₂ Q:mP}{i:A₀⟶A₁}{y:A₀⟶A₂}{l:A₁⟶P}{h:A₂⟶P}{k:B₀⟶B₁}{p:B₀⟶B₂}{n:B₁⟶Q}{o:B₂⟶Q}(t:mJ i y l h)(a:mJ k p n o)(b:A₀⟶B₀)(e:A₁⟶B₁)(c:A₂⟶B₂)(fP:P⟶Q)[Mono b][Mono c](r:b≫k=i≫e)(D:b≫p=y≫c)(v:e≫n=l≫fP)(x:c≫o=h≫fP)(H:Mono (desc e k r.symm))(z:lo b)(A:lo e)(B:lo c):lo fP:=by
 let u:=desc e k r.symm;have E:lo u:=cm (bk (kV i b).flip z) ((inl_desc e k r.symm).symm▸A);let d:=pushout.inl c h;let j:=pushout.inr c h
 let w:=desc (f:=i) (g:=b) (l≫j) (p≫d) (by
  rw[<-z1,t.w,z1,<-z4,<-z1,<-D,z1])
 let q:=desc (f:=c) (g:=h) o fP x;have C:mJ u w n q:=⟨⟨z2 (by simp only[u,w,q,j,inl_desc_assoc,z1,inr_desc,v])
  (by simp only[u,w,q,d,inr_desc_assoc,z1,inl_desc,a.w])⟩,⟨PushoutCocone.IsColimit.mk _
   (fun s=>a.desc s.inl (d≫s.inr) (by
    have:=pushout.inr i b≫=s.condition;simpa only[u,w,inr_desc_assoc,z1] using this))
   (fun s=>a.inl_desc _ _ _)
   (fun s=>z2
    (by dsimp only[q,d];rw[inl_desc_assoc,a.inr_desc])
    (t.hom_ext
     (by
      have:=pushout.inl i b≫=s.condition;simp only[u,w,inl_desc_assoc,z1] at this;dsimp only[q,j];rw[inr_desc_assoc,<-z1,<-v,z1,a.inl_desc,this])
     (by dsimp only[q,j,d];rw[inr_desc_assoc,<-z1,<-x,z1,a.inr_desc,condition_assoc])))
   (fun s m F G=>a.hom_ext (F.trans (a.inl_desc _ _ _).symm)
    (by rw[a.inr_desc,<-G,<-z1];dsimp only[q,d];rw[inl_desc]))⟩⟩
 rw[show fP=j≫q from (inr_desc _ _ _).symm];exact aZ (bk (kV c h) B) (bk C E)
lemma da{A B:mP}{f:A⟶B}(k:lo f)(K:mP):lo (f▷K):=fun Z o=>by
 have j:((ihom K).obj Z).KanComplex:=cu K Z;let e:∀X:mP,(X⊗K⟶Z)->(X⟶(ihom K).obj Z):=fun X u=>curry ((β_ K X).hom≫u);let b:∀X:mP,(X⟶(ihom K).obj Z)->(X⊗K⟶Z):=fun X v=>(β_ X K).hom≫uncurry v
 have i:∀h:B⊗K⟶Z,e A ((f▷K)≫h)=f≫e B h:=fun h=>aT (by
  dsimp[e];rw[lj,mm,mm,braiding_naturality_right_assoc])
 have a:∀{X:mP}(u v:X⊗K⟶Z),lq u v↔lq (e X u) (e X v):=fun{X} u v=>by
  let s:K⊗(X⊗Δ[1])≅(X⊗K)⊗Δ[1]:=(α_ K X Δ[1]).symm≪≫whiskerRightIso (β_ K X) Δ[1];refine⟨fun⟨H,c,d⟩=>⟨curry (s.hom≫H),aT ?_,aT ?_⟩,fun⟨H,c,d⟩=>⟨s.inv≫uncurry H,?_,?_⟩⟩
  · rw[lj,mm];have:(K◁(ι₀:X⟶X⊗Δ[1]))≫s.hom=(β_ K X).hom≫ι₀:=rfl;rw[reassoc_of% this,c];exact(mm _).symm
  · rw[lj,mm];have:(K◁(ι₁:X⟶X⊗Δ[1]))≫s.hom=(β_ K X).hom≫ι₁:=rfl;rw[reassoc_of% this,d];exact(mm _).symm
  · have:(ι₀:X⊗K⟶_)≫s.inv=(β_ X K).hom≫(K◁ι₀):=rfl;rw[reassoc_of% this,<-lj,c];dsimp[e];rw[mm,ku]
  · have:(ι₁:X⊗K⟶_)≫s.inv=(β_ X K).hom≫(K◁ι₁):=rfl;rw[reassoc_of% this,<-lj,d];dsimp[e];rw[mm,ku]
 refine⟨fun g=>?_,fun m n h=>?_⟩
 · obtain⟨w,l⟩:=(k _ j).1 (e A g);refine⟨b B w,(a _ _).mpr ?_⟩
   have:e B (b B w)=w:=aT (by
    dsimp[e,b];rw[mm,ku])
   simpa[i,this] using l
 · exact(a _ _).mpr ((k _ j).2 _ _ (by simpa[<-i] using (a _ _).mp h))
lemma fh(K:mP){A B:mP}{f:A⟶B}(b:lo f):lo (K◁f):=by
 have a:(K◁f)=(β_ K A).hom≫(f▷K)≫(β_ B K).hom:=kt _ _ rfl rfl;rw[a];exact aZ (aO _) (aZ (da b K) (aO _))
lemma b7{A B C D:mP}{f:A⟶B}{g:C⟶D}(a:lo f)(b:lo g):lo (f⊗ₘ g):=by
 rw[tensorHom_def];exact aZ (da a C) (fh B b)
lemma c5:lb (Δ[0]:mP):=by
 change lo _;rw[show isTerminalObj₀.from Δ[0]=𝟙 Δ[0] from kX _ _];exact bm Δ[0]
lemma aR{X Y:mP}{f:X⟶Y}(a:lo f):lb X↔lb Y:=by
 have b:f≫lp Y=lp X:=kX _ _;refine⟨fun c=>cm a ?_,fun d=>?_⟩
 · rw[b];exact c
 · exact show lo (lp X) from b▸aZ a d
lemma dV{X Y:mP}(f:X⟶Y)(a:lb X)(b:lb Y):lo f:=bh b
  ((kX
   (f≫lp Y)
   (lp X)).symm▸a)
lemma cv{X:mP}(v:X _⦋0⦌)(h:lq (mF v) (𝟙 X)):lb X:=b8 (lp X)
  (k6 v) h
  (cw (kX _ _))
lemma eV:(Δ[0]:mP).KanComplex:=by
 change IsFibrant (Δ[0]:mP);have:IsIso (terminal.from (Δ[0]:mP)):=⟨lp _,kX _ _,lW _ _⟩;rw[isFibrant_iff];exact e9 _
lemma bl{X:mP}{n:ℕ}(r:Fin (n+2))(u:Δ[n+1]⟶X):lR (stdSimplex.δ r≫u)=X.δ r (lR u):=by
 rw[k5];exact kL (u.naturality (lF r).op) (mj (𝟙 ⦋n+1⦌))
lemma dZ:(zT (zS Bool)).KanComplex:=by
 rw[KanComplex.iff];intro n i f t;let c:Fin (n+2):=if i=0 then 1 else 0
 have e:c≠i:=by
  dsimp[c];split_ifs with v
  · rw[v];simp
  · exact Ne.symm v
 let b:Bool:=((lR (f c e)).obj 0).as;have q:∀{m:ℕ} (s:lY (zS Bool) m) (k l:Fin (m+1)),(s.obj k).as=(s.obj l).as:=fun s k l=>kk (eq_of_hom (s.map (z8 (mx k)))) (eq_of_hom (s.map (z8 (mx l))))
 have y:∀(j:Fin (n+2)) (d:j≠i) (a:Fin (n+1)),((lR (f j d)).obj a).as=b:=by
  intro j d a;rw[q (lR (f j d)) a 0];by_cases o:j=c
  · subst o;rfl
  · cases n with
    | zero=>
     rcases i with⟨iv,yP⟩;rcases j with⟨jv,yQ⟩;change iv<2 at yP;change jv<2 at yQ;have:jv≠iv:=fun h=>d (mT h);have:c.1≠iv:=fun h=>e (mT h);have:c.1<2:=c.2;exact mG (o (mT (by omega)))
    | succ m=>
     have g:∀(r:Fin (m+2)) (u:Δ[m+1]⟶zT (zS Bool)),((lR (stdSimplex.δ r≫u)).obj 0).as=((lR u).obj 0).as:=fun r u=>(mR (fun x=>(x.obj 0).as) (bl r u)).trans (q (lR u) (r.succAbove 0) 0)
     rcases lt_or_gt_of_ne o with z|hgt
     · have p:=mR (fun w:Δ[m]⟶zT (zS Bool)=>((lR w).obj 0).as) (t j c d e z);exact kk (g _ (f j d)) (p.trans (g _ (f c e)))
     · have p:=mR (fun w:Δ[m]⟶zT (zS Bool)=>((lR w).obj 0).as) (t c j e d hgt);exact kk (g _ (f j d)) (kk p (g _ (f c e)))
 refine⟨mF (ll ⟨b⟩),fun j d=>kK
  (ComposableArrows.ext (fun a=>Discrete.ext (y j d a).symm)
   fun _ _=>lL _ _)⟩
lemma ec:¬lq (k6 (ll ⟨true⟩):Δ[0]⟶zT (zS Bool)) (k6 (ll ⟨false⟩)):=by
 rintro⟨H,f,h⟩;let d0:Δ[1]⟶Δ[0]⊗Δ[1]:=kA (lp _) (𝟙 _);let a:lY (zS Bool) 1:=lR (d0≫H);have b:stdSimplex.δ (1:Fin 2)≫d0=ι₀:=kt _ _ (kX _ _) (by rw[z1,lift_snd,lV,d8,z1,whiskerLeft_snd,<-z1,<-z1,kX (_≫_) (𝟙 Δ[0]),lU]);have c:stdSimplex.δ (0:Fin 2)≫d0=ι₁:=kt _ _ (kX _ _) (by rw[z1,lift_snd,lV,dC,z1,whiskerLeft_snd,<-z1,<-z1,kX (_≫_) (𝟙 Δ[0]),lU]);have d:(a.obj 0).as=true:=by
  have:=mR (fun g:Δ[0]⟶zT (zS Bool)=>((lR g).obj 0).as) ((kk (ma _ _ _) (mR (·≫H) b)).trans f);exact kk (mR (fun x:lY (zS Bool) 0=>(x.obj 0).as) (bl (1:Fin 2) (d0≫H))) (this.trans (mR (fun x:lY (zS Bool) 0=>(x.obj 0).as) ((lR (X:=zT (zS Bool)) (n:=⦋0⦌)).apply_symm_apply (ll ⟨true⟩))))
 have e:(a.obj 1).as=false:=by
  have:=mR (fun g:Δ[0]⟶zT (zS Bool)=>((lR g).obj 0).as) ((kk (ma _ _ _) (mR (·≫H) c)).trans h);exact kk (mR (fun x:lY (zS Bool) 0=>(x.obj 0).as) (bl (0:Fin 2) (d0≫H))) (this.trans (mR (fun x:lY (zS Bool) 0=>(x.obj 0).as) ((lR (X:=zT (zS Bool)) (n:=⦋0⦌)).apply_symm_apply (ll ⟨false⟩))))
 exact l3 (kk d ((eq_of_hom (a.map' 0 1)).trans e))
lemma fA{X:mP}(d:lb X):Nonempty (X _⦋0⦌):=by
 by_contra b
 have a:IsEmpty (X _⦋0⦌):=not_nonempty_iff.mp b;have c:lp X≫(k6 (ll ⟨true⟩):Δ[0]⟶zT (zS Bool))=lp X≫k6 (ll ⟨false⟩):=kc (fun n x=>mG (a.false (X.map (k7 ⦋0⦌ n.unop 0).op x)));exact ec ((d _ dZ).2 _ _ (cw c))
lemma aN{X:mP}{n:ℕ}{s t:bF X n}(b:s.al=t.al)(hb:∀(m:ℕ) (φ:Fin (m+1) →o Fin (n+1)) (d:∀a:Fin (m+1),s.al (φ a)=false) (e:∀a:Fin (m+1),t.al (φ a)=false),s.ah m φ d=t.ah m φ e):s=t:=by
 cases s with|mk w9 d₁ xX wB=>
 cases t with|mk w6 d₂ w4 wC=>
 dsimp at b hb;subst b;have c:xX=w4:=y0 fun m=>y0 fun φ=>y0 fun h=>hb m φ h h;subst c;rfl
def bo:mP⥤mP where
 obj:=bU
 map f:=
  {app:=fun _=>ml fun s=>
    {al:=s.al
     an:=s.an
     ah:=fun m b a=>f.app (op ⦋m⦌) (s.ah m b a)
     am:=fun e c d b a=>by
      rw[s.am];exact kL (f.naturality d.op) (s.ah c b a)}
   naturality:=fun _ _ _=>kQ _ _ fun _=>aN rfl fun _ _ _ _=>rfl}
 map_id _:=kc (fun _ _=>aN rfl fun _ _ _ _=>rfl)
 map_comp _ _:=kc (fun _ _=>aN rfl fun _ _ _ _=>rfl)
lemma dG{X Y:mP}(f:X⟶Y):aI X≫bo.map f=f≫aI Y:=kc (fun n σ=>aN (s:=(bo.map f).app n ((aI X).app n σ))
  (t:=(aI Y).app n (f.app n σ)) rfl
  fun m a _ _=>by
   exact kL (f.naturality (op (k3 a:⦋m⦌⟶n.unop))) σ)
instance gv (X:mP):Mono (aI X):=by
 rw[kM];intro n;rw[lx];intro c d h;have e:∀(s t:bF X n.unop.len),s=t->∀(f:∀a,s.al a=false)(ht:∀a,t.al a=false),s.ah n.unop.len mv f=t.ah n.unop.len mv ht:=by
  rintro s _ rfl _ _;rfl
 have b:∀σ:X.obj n,((aI X).app n σ).ah n.unop.len mv (fun _=>rfl)=σ:=fun σ=>by
  cases n using Opposite.rec with|op m=>
  cases m using lr with|_ k=>
  exact kL (X.map_id (op ⦋k⦌)) σ
 exact kk (b c) ((e _ _ h _ _).trans (b d))
lemma hG(X:mP):lq (mF (bp X)) (𝟙 (bU X)):=by
 let H:bU X⊗Δ[1]⟶bU X:=
  {app:=fun _=>ml fun⟨s,b⟩=>
    {al:=fun i=>if(j7 (mN b)) i=0 then true else s.al i
     an:=fun i j g e=>by
      dsimp at e ⊢;split_ifs with n
      · rfl
      · split_ifs at e with hj0
        · have h:=(j8 (mN b)) g
          rw[hj0] at h;exact mG (n (mD h (mx _)))
        · exact s.an i j g e
     ah:=fun m f d=>s.ah m f fun a=>by
      have c:=d a;split_ifs at c
      exact c
     am:=fun k l p f d=>s.am k l p f fun a=>by
      have c:=d a;split_ifs at c
      exact c}
   naturality:=fun _ _ _=>kQ _ _ fun _=>by
    dsimp;exact aN rfl fun _ _ _ _=>rfl}
 exact⟨H,kc (fun _ _=>by
  dsimp[H];exact aN (y0 fun _=>rfl) fun _ _ o _=>l3 (o 0)),kc (fun _ _=>by
   dsimp[H];exact aN (y0 fun _=>rfl) fun _ _ _ _=>rfl)⟩
lemma cK(X:mP):lb (bU X):=cv (bp X) (hG X)
lemma dM{X Y:mP}{f:X⟶Y}[Mono f](n:lo f):lo (desc (bo.map f≫pushout.inl _ _) (pushout.inr _ _) (by exact(kk (ma _ _ _) (dG f=≫pushout.inl (aI Y) (lp Y))).trans ((ma _ _ _).trans ((f≫=z4).trans (kk (ma _ _ _) (kX (f≫_) _=≫_))))):aK X⟶aK Y):=by
 have k:Mono (bo.map f):=by
  rw[kM];intro⟨m⟩;induction m using lr with|_ d=>
  rw[lx];intro a b h;have o:=fun q=>(lx (f.app (op ⦋q⦌))).mp ((kM f).mp ‹ _ › _);have j:(bo.map f).app (op ⦋d⦌) a=(bo.map f).app (op ⦋d⦌) b:=h;exact aN (s:=a) (t:=b) (mR (bF.al (X:=Y)) j) fun q g c l=>o q ((show ∀(u v:bF Y d) hu hv,u=v->u.ah q g hu=v.ah q g hv by rintro _ _ _ _ rfl;rfl) ((bo.map f).app _ a) ((bo.map f).app _ b) c l j)
 refine cM (kV _ _) (kV _ _) f (bo.map f) (𝟙 Δ[0]) _ (dG f).symm (kX _ _) (inl_desc _ _ _).symm (by rw[lU];exact(inr_desc _ _ _).symm) (@gw _ _ _ _ _ _ _ (aI Y) k (gv Y) (dG f) fun⟨m⟩ a b e=>?_) n
  (dV _ (cK X)
   (cK Y)) (bm _)
 induction m using lr with|_ d=>
 have c:a.al=fun _=>false:=mR bF.al e;refine⟨a.ah d mv (fun i=>congrFun c i),aN c.symm fun q g _ _=>(a.am q d (k3 g) mv _).symm,?_⟩
 exact((show ∀(u v:bF Y d) hu hv,u=v->u.ah d mv hu=v.ah d mv hv by rintro _ _ _ _ rfl;rfl) _ _ (fun i=>congrFun c i) (fun _=>rfl) e).trans (kL (Y.map_id _) b)
lemma eH{A B D:mP}(i:A⟶B)[Mono i](g:A⟶D)(l:lb D)(t:lb (y4 i (lp A))):lb (y4 i g):=fun Z m=>by
 let tA:=lp A;let b:=k6 (fA l).some≫pushout.inr i g
 refine⟨fun f=>?_,fun y C h=>by
  simpa only[<-Category.assoc,isTerminalObj₀.hom_ext (b≫_) (𝟙 Δ[0]),lU]
   using aS b h⟩
 obtain⟨z,o⟩:=(l Z m).1 (pushout.inr i g≫f);obtain⟨h,k,j⟩:=bj o;let sq0:=ks (zF) i (stdSimplex.δ (1:Fin 2));have r:zB sq0.ι (terminal.from Z):=zK sq0 gz _ ((fibration_iff _).mp (by rwa[<-isFibrant_iff]));have n:∀W:mP,(W◁stdSimplex.δ (1:Fin 2))=kC W Δ[0]≫ι₀:=fun W=>kt _ _ rfl (kc (fun _ x=>lu (kb (fun c=>by change succAbove (1:Fin 2) ((j7 (mN x.2)) c)=0;rw[eq_zero ((mN x.2).toOrderHom c)];rfl))))
 have sq:CommSq (desc (kC B Δ[0]≫pushout.inl i g≫f) ((g▷Δ[1])≫h) ((show(A◁_)≫_=(i▷Δ[0])≫_ by rw[n A,z1,ι₀_comp_assoc,k,<-condition_assoc,<-whiskerRight_fst_assoc]).symm):sq0.pt⟶Z)
  sq0.ι (terminal.from Z) (terminal.from _):=⟨lW _ _⟩
 have:sq.HasLift:=r.sq_hasLift sq;have d:(i▷Δ[1])≫sq.lift=(g▷Δ[1])≫h:=kk (inr_desc_assoc _ _ _ sq.lift) ((pushout.inr _ _≫=sq.fac_left).trans (inr_desc _ _ _));have p:ι₀≫sq.lift=pushout.inl i g≫f:=by{have e:=kk (inl_desc_assoc _ _ _ sq.lift) ((pushout.inl _ _≫=sq.fac_left).trans (inl_desc _ _ _));have:=kA (𝟙 B) (lp B)≫=e;rw[show((zF).obj B).map (stdSimplex.δ (1:Fin 2))=B◁stdSimplex.δ (1:Fin 2) from rfl,n B] at this;exact kk (lU _) (kk (CartesianMonoidalCategory.lift_fst_assoc (𝟙 B) (lp B) (ι₀≫sq.lift)) (((ma _ _ sq.lift).trans this).trans ((CartesianMonoidalCategory.lift_fst_assoc _ _ _).trans (lU _))))}
 let u:y4 i tA⟶Z:=desc (ι₁≫sq.lift) z (by rw[<-ι₁_comp_assoc,d,ι₁_comp_assoc,j,<-z1,kX (g≫_) tA]);let q:y4 i g⟶y4 i tA:=desc (pushout.inl i tA) (lp D≫pushout.inr i tA) (by rw[z4,<-z1,kX (g≫_) tA]);let a:=(kV i g).map (z7 Δ[1]);have s:lq (q≫u) f:=bj ⟨a.desc sq.lift h d,z2 ((ι₀_comp_assoc _ _).trans ((mR (ι₀≫·) (a.inl_desc _ _ _)).trans p)) ((ι₀_comp_assoc _ _).trans ((mR (ι₀≫·) (a.inr_desc _ _ _)).trans k)),z2 ((ι₁_comp_assoc _ _).trans ((mR (ι₁≫·) (a.inl_desc _ _ _)).trans (kk (inl_desc _ _ _) (inl_desc_assoc _ _ _ u).symm))) ((ι₁_comp_assoc _ _).trans ((mR (ι₁≫·) (a.inr_desc _ _ _)).trans (j.trans ((mR (lp D≫·) (inr_desc _ _ _).symm).trans (kk (ma _ _ u) (inr_desc_assoc _ _ _ u).symm)))))⟩;obtain⟨w,v⟩:=(t Z m).1 u;refine⟨w,a9 ?_ s⟩
 exact(kX (q≫_) _=≫w)▸((ma q _ w).symm▸aS q v)
def gS(Q:mP):lP Q⟶Q where
 app _:=ml z6
 naturality _ _ _:=rfl
lemma io{P Q:mP}(f:P⟶Q):quasicategoryCoreFunctor.map f≫gS Q=gS P≫f:=rfl
lemma eo{P Q:mP}{p:P⟶Q}(hp:aU p)(e:P _⦋1⦌)(he:IsEquivEdge Q (p.app (op ⦋1⦌) e)):IsEquivEdge P e:=by
 rcases he with⟨gQ,hQ,τ₁Q,τ₂Q,d,q,h3,h4,h5,h6⟩;have B:∀{a b}(A:a⟶b) x,p.app (op a) (P.map A.op x)=Q.map A.op (p.app _ x):=fun A x=>kL (p.naturality A.op) x
 have Z:∀(x y:P _⦋0⦌)(w:Q _⦋1⦌),Q.δ 1 w=p.app _ x->Q.δ 0 w=p.app _ y->∃u:P _⦋1⦌,P.δ 1 u=x∧P.δ 0 u=y∧p.app _ u=w:=fun x y w hx hy=>by
  obtain⟨G,Y,W⟩:=fD (k6 x) (k6 y);have:=hp 1
  have C:CommSq G (mO 1).ι p (k6 w):=⟨boundary.hom_ext fun i=>by
   fin_cases i
   · change(boundary.ι (0:Fin 2)≫G)≫p=boundary.ι (0:Fin 2)≫_;rw[W,boundary.ι_ι_assoc];exact kK (by rw[SSet.yonedaEquiv_symm_comp,k4];exact hy.symm)
   · change(boundary.ι (1:Fin 2)≫G)≫p=boundary.ι (1:Fin 2)≫_;rw[Y,boundary.ι_ι_assoc];exact kK (by rw[SSet.yonedaEquiv_symm_comp,k4];exact hx.symm)⟩
  refine⟨lR C.lift,?_,?_,(k5 _ _).symm.trans ((mR lR C.fac_right).trans (k4 _ _))⟩
  · rw[<-bl,<-boundary.ι_ι (1:Fin 2),z1,C.fac_left,Y];exact k4 _ _
  · rw[<-bl,<-boundary.ι_ι (0:Fin 2),z1,C.fac_left,W];exact k4 _ _
 have hT:∀(u:Fin 3->P _⦋1⦌)(N:Q _⦋2⦌),P.δ 1 (u 0)=P.δ 0 (u 2)->P.δ 0 (u 0)=P.δ 0 (u 1)->P.δ 1 (u 1)=P.δ 1 (u 2)->(∀k,Q.δ k N=p.app _ (u k))->∃H:P _⦋2⦌,∀k,P.δ k H=u k:=fun u N a0 ar a1 ht=>by
  let I:Fin 3->Fin 3 →o Fin 2:=fun k=>⟨fun v=>if v.1≤(if k=0 then 1 else 0) then 0 else 1,fun a b h=>by have:a.1≤b.1:=h;dsimp;split_ifs<;>first|exact z9|exact mx 1|omega⟩
  let D:Fin 3->∀{z},(z⟶⦋2⦌)->P.obj (op z):=fun k {_} φ=>P.map (k3 ((I k).comp φ.toOrderHom)).op (u k)
  have F:∀{z}(φ:z⟶⦋2⦌) k (c:Fin 2),(∀a,I k (φ.toOrderHom a)=c)->D k φ=P.map (k7 z ⦋0⦌ 0).op (P.δ (1-c) (u k)):=fun φ k c hc=>by{have:(k3 ((I k).comp φ.toOrderHom):_⟶⦋1⦌)=k7 _ ⦋0⦌ 0≫lF (1-c):=kb (fun a=>(hc a).trans (by fin_cases c<;>rfl));dsimp[D];rw[this,op_comp,P.map_comp];rfl}
  have V:∀{z}(φ:z⟶⦋2⦌) r t,(∀a,φ.toOrderHom a≠r)->(∀a,φ.toOrderHom a≠t)->D r φ=D t φ:=by
   suffices h:∀{z}(φ:z⟶⦋2⦌) r t,r<t->(∀a,φ.toOrderHom a≠r)->(∀a,φ.toOrderHom a≠t)->D r φ=D t φ from fun{_} φ r t d q=>(lt_trichotomy r t).elim (fun l=>h φ r t l d q)
     (fun o=>o.elim (fun e=>e▸rfl) fun l=>(h φ t r l q d).symm)
   intro z φ r t ck d q;fin_cases r<;>fin_cases t<;>try exact mW ck (by decide)
   · exact(F φ 0 1 fun c=>by have:=d c;have:=q c;generalize φ.toOrderHom c=v at* ;fin_cases v<;>first|rfl|contradiction).trans ((mR _ ar).trans (F φ 1 1 fun c=>by have:=d c;have:=q c;generalize φ.toOrderHom c=v at* ;fin_cases v<;>first|rfl|contradiction).symm)
   · exact(F φ 0 0 fun c=>by have:=d c;have:=q c;generalize φ.toOrderHom c=v at* ;fin_cases v<;>first|rfl|contradiction).trans ((mR _ a0).trans (F φ 2 1 fun c=>by have:=d c;have:=q c;generalize φ.toOrderHom c=v at* ;fin_cases v<;>first|rfl|contradiction).symm)
   · exact(F φ 1 0 fun c=>by have:=d c;have:=q c;generalize φ.toOrderHom c=v at* ;fin_cases v<;>first|rfl|contradiction).trans ((mR _ a1).trans (F φ 2 0 fun c=>by have:=d c;have:=q c;generalize φ.toOrderHom c=v at* ;fin_cases v<;>first|rfl|contradiction).symm)
  let E:∀{m} (s:(mO 2).obj m),Fin 3:=fun s=>if ∀a,(j7 (mN s.1)) a≠0 then 0 else if ∀a,(j7 (mN s.1)) a≠1 then 1 else 2
  have M:∀{m} (s:(mO 2).obj m) a,(j7 (mN s.1)) a≠E s:=fun s=>by
   dsimp[E];split_ifs with T d;exacts[T,d,fun a ha=>s.2 fun k=>by
    simp only[not_forall,not_not] at T d;fin_cases k;exacts[T,d,⟨a,ha⟩]]
  let G:(mO 2:mP)⟶P:=
   {app:=fun _=>ml fun s=>D (E s) (mN s.1)
    naturality:=fun _ _ A=>kQ _ _ fun s=>(V (mN (((mO 2:mP).map A s).1)) (E ((mO 2:mP).map A s)) (E s) (M _) (fun a=>M s (j7 A.unop a))).trans (kZ P (k3 ((I (E s)).comp (j7 (mN s.1)))).op A (u (E s)))}
  have U:∀k:Fin 3,boundary.ι k≫G=k6 (u k):=fun k=>kc (fun m x=>(V _ _ k (M ((boundary.ι k).app m x)) (fun a=>l4 k ((j7 (mN x)) a))).trans (mR (fun f:m.unop⟶⦋1⦌=>P.map f.op (u k)) (kb (fun a=>(show ∀(j:Fin 3)(c:Fin 2),I j (j.succAbove c)=c by intro j c;fin_cases j<;>fin_cases c<;>rfl) k _))))
  have:=hp 2
  have C:CommSq G (mO 2).ι p (k6 N):=⟨boundary.hom_ext fun k=>by
   rw[<-z1,U k,boundary.ι_ι_assoc];apply kK;rw[k5,bl,k4,k4,ht k]⟩
  exact⟨lR C.lift,fun k=>kk (bl k C.lift) ((mR lR (by rw[<-boundary.ι_ι k,z1,C.fac_left,U k])).trans (k4 lR (u k)))⟩
 have J:∀{S:mP}(i j:Fin 2)(h:i≤j)(H:S _⦋2⦌),S.δ i (S.δ j.succ H)=S.δ j (S.δ i.castSucc H):=fun{S} i j h H=>kL (kO (X:=S) (n:=0) h) H;have K:∀{S:mP}(x:S _⦋0⦌),S.δ 0 (S.σ 0 x)=x:=fun{S} x=>kL (ky (X:=S) (n:=0) (i:=0)) x;have L:∀{S:mP}(x:S _⦋0⦌),S.δ 1 (S.σ 0 x)=x:=fun{S} x=>kL (kz (X:=S) (n:=0) (i:=0)) x;obtain⟨g,bs,a2,bL⟩:=Z (P.δ 0 e) (P.δ 1 e) gQ (by rw[<-q,(show p.app _ (P.δ _ e)=Q.δ _ (p.app _ e) from B (lF _) e),<-d];exact(J 0 1 (mx _) τ₁Q).symm)
  (by rw[<-q,(show p.app _ (P.δ _ e)=Q.δ _ (p.app _ e) from B (lF _) e),<-K (Q.δ 1 (p.app _ e)),<-h3];exact(J 0 0 z9 τ₁Q).symm)
 obtain⟨h,b3,b2,cd⟩:=Z (P.δ 0 e) (P.δ 1 e) hQ (by rw[<-h4,(show p.app _ (P.δ _ e)=Q.δ _ (p.app _ e) from B (lF _) e),<-L (Q.δ 0 (p.app _ e)),<-h6];exact J 1 1 z9 τ₂Q)
  (by rw[<-h4,(show p.app _ (P.δ _ e)=Q.δ _ (p.app _ e) from B (lF _) e),<-h5];exact J 0 1 (mx _) τ₂Q)
 obtain⟨ai,O⟩:=hT ![g,P.σ 0 (P.δ 1 e),e] τ₁Q bs (a2.trans (K _).symm) (L _) fun k=>by fin_cases k;exacts[q.trans bL.symm,h3.trans ((mR (Q.σ 0) ((show p.app _ (P.δ _ e)=Q.δ _ (p.app _ e) from B (lF _) e)).symm).trans (B (lG (0:Fin 1)) (P.δ 1 e)).symm),d]
 obtain⟨ak,R⟩:=hT ![e,P.σ 0 (P.δ 0 e),h] τ₂Q b2.symm (K _).symm ((L _).trans b3.symm) fun k=>by fin_cases k;exacts[h5,h6.trans ((mR (Q.σ 0) (B _ e).symm).trans (B _ _).symm),h4.trans cd.symm]
 exact⟨g,h,ai,ak,O 2,O 0,O 1,R 2,R 0,R 1⟩
lemma ct{P Q:mP}{p:P⟶Q}(c:aU p):aU (quasicategoryCoreFunctor.map p):=fun n=>⟨fun{u v} sq=>by
  have:=c n;have a:CommSq (u≫gS P) (mO n).ι p (v≫gS Q):=⟨(ma u (gS P) p).trans ((mR (u≫·) (io p)).trans (kk (ma u _ _) ((mR (·≫gS Q) sq.w).trans (ma _ v _))))⟩
  let l:Δ[n]⟶lP P:=
   {app:=fun m=>ml fun x=>⟨a.lift.app m x,fun b=>eo c _ (by
     have e:p.app (op ⦋1⦌) (P.map b.op (a.lift.app m x))=Q.map b.op (p.app m (a.lift.app m x)):=kL (p.naturality b.op) (a.lift.app m x);have d:p.app m (a.lift.app m x)=(v.app m x).1:=(kd a.fac_right m) x;rw[e,d];exact(v.app m x).2 b)⟩
    naturality:=fun _ _ f=>kQ _ _ fun x=>mw
     (kL (a.lift.naturality f) x)}
  exact⟨⟨{
   l:=l
   fac_left:=kc (fun m x=>mw
    ((kd a.fac_left m) x))
   fac_right:=kc (fun m x=>mw
    ((kd a.fac_right m) x))}⟩⟩⟩
lemma eK{J:Type}[SmallCategory J][IsFiltered J]{A B:mP}(i:A⟶B)[A.Finite][B.Finite]{E D:J⥤mP}(a:E⟶D)(p:∀j:J,zB i (a.app j)):zB i (colimMap a):=⟨fun{u v} sq=>by
  obtain⟨c,e,g⟩:=exists_hom_of_isColimit (lC E) u;obtain⟨wI,f,h⟩:=exists_hom_of_isColimit (lC D) v;change e≫mI E c=u at g;change f≫mI D wI=v at h;subst g h;have o:(e≫a.app c)≫mI D c=(i≫f)≫mI D wI:=by
   simpa[z1] using sq.w
  obtain⟨d,k,n,m⟩:=IsFinitelyPresentable.exists_eq_of_isColimit (lC D) _ _ o;have:=p d;have b:CommSq (e≫E.map k) i (a.app d) (f≫D.map n):=⟨by rw[z1,a.naturality k,<-z1,m,z1]⟩
  exact⟨⟨{
   l:=b.lift≫mI E d
   fac_left:=by rw[<-z1,b.fac_left,z1,colimit.w]
   fac_right:=by
    rw[z1,ι_colimMap,<-z1,b.fac_right,z1,colimit.w]}⟩⟩⟩
lemma dW{J:Type}[SmallCategory J][IsFiltered J]{E D:J⥤mP}(a:E⟶D)(b:∀j:J,aU (a.app j)):aU (colimMap a):=fun n=>eK (mO n).ι a fun j=>b j n
lemma ff{J:Type}[SmallCategory J][IsFiltered J](D:J⥤mP)(c:∀j:J,(D.obj j).Quasicategory):(colimit D).Quasicategory:=⟨fun _ _ a b e=>by
  obtain⟨j,u,f⟩:=exists_hom_of_isColimit (lC D) a;have:(D.obj j).Quasicategory:=c j;obtain⟨l,d⟩:=kN b e u;exact⟨l≫mI D j,kk f ((mR (·≫mI D j) d).trans (ma _ l _))⟩⟩
lemma eW{J:Type}[SmallCategory J][IsFiltered J](E:J⥤mP):IsIso (colimit.desc (E⋙kU) (quasicategoryCoreFunctor.mapCocone (mb E))):=by
 let bs:=colimit.desc (E⋙kU) (quasicategoryCoreFunctor.mapCocone (mb E));have N:∀j n s,bs.app n ((mI (E⋙kU) j).app n s)=(quasicategoryCoreFunctor.map (mI E j)).app n s:=fun j n s=>(kd (colimit.ι_desc _ j) n) s;rw[NatTrans.isIso_iff_isIso_app];intro n;rw[isIso_iff_bijective];have O:=fun m=>ld ((evaluation _ (Type 0)).obj m) (lC E);have P:=ld ((evaluation _ (Type 0)).obj n) (lC (E⋙kU));refine⟨fun a2 bd hu=>?_,fun y=>?_⟩
 · obtain⟨ak,a0,rfl⟩:=kp P a2;obtain⟨ar,a1,rfl⟩:=kp P bd;obtain⟨k,I,L,b1⟩:=(Types.FilteredColimit.isColimit_eq_iff _ (O n)).mp (mR z6 (kk (N ak n a0) (hu.trans (N ar n a1))));exact(Types.FilteredColimit.isColimit_eq_iff _ P).mpr ⟨k,I,L,mw b1⟩
 · have Z:∀{ι:Type} [Finite ι] (m:ι->lH) (z:∀a,(colimit E).obj (m a)),∃(k:J) (x:∀a,(E.obj k).obj (m a)),∀a,(mI E k).app (m a) (x a)=z a:=by
    intro ι _ m z;cases nonempty_fintype ι;classical
    suffices ∀s:Finset ι,∃(k:J) (x:∀a,a∈s->(E.obj k).obj (m a)),∀a (h:a∈s),(mI E k).app _ (x a h)=z a from
     let ⟨k,x,hx⟩:=this Finset.univ;⟨k,fun a=>x a (l9 a),fun a=>hx a _⟩
    refine Finset.induction ⟨IsFiltered.nonempty.some,fun _ h=>mW h (by simp),fun _ h=>mW h (by simp)⟩ fun a s _ ⟨wJ,q,hx₁⟩=>?_
    obtain⟨p,Y,b0⟩:=kp (O (m a)) (z a);refine⟨IsFiltered.max wJ p,fun b K=>if e:b=a then e▸(E.map (IsFiltered.rightToMax wJ p)).app _ Y
     else (E.map (IsFiltered.leftToMax wJ p)).app _ (q b (Finset.mem_of_mem_insert_of_ne K e)),fun b K=>?_⟩
    by_cases e:b=a
    · subst e;dsimp;rw[zO rfl];exact((kd (colimit.w E (IsFiltered.rightToMax wJ p)) _) Y).trans b0
    · simp only[e, ↓ reduceDIte];exact((kd (colimit.w E (IsFiltered.leftToMax wJ p)) _) _).trans (hx₁ b _)
   have b2:∀{ι:Type} [Finite ι] (j:J) (q D:ι->(E.obj j) _⦋1⦌),(∀a,(mI E j).app _ (q a)=(mI E j).app _ (D a))->∃(k:J) (f:j⟶k),∀a,(E.map f).app _ (q a)=(E.map f).app _ (D a):=by
    intro ι _ j q D he;cases nonempty_fintype ι;classical
    suffices ∀s:Finset ι,∃(k:J) (f:j⟶k),∀a∈s,(E.map f).app _ (q a)=(E.map f).app _ (D a) from
     let ⟨k,f,h⟩:=this Finset.univ;⟨k,f,fun a=>h a (l9 a)⟩
    refine Finset.induction ⟨j,𝟙 j,by simp⟩ fun a s _ ⟨wJ,I,h₁⟩=>?_
    have W:=fun z=>(kd (colimit.w E I) (op ⦋1⦌)) z;obtain⟨p,L,ai⟩:=(isColimit_eq_iff' (O _) _ _).mp ((W (q a)).trans ((he a).trans (W (D a)).symm));refine⟨p,I≫L,fun b K=>?_⟩;simp only[E.map_comp,NatTrans.comp_app,z3]
    exact(Finset.mem_insert.mp K).elim (fun e=>e▸ai) fun h=>mR _ (h₁ b h)
   let Φ:=⦋1⦌⟶n.unop;have:Finite Φ:=Finite.of_injective (fun c:Φ=>(c.toOrderHom:Fin 2->_)) fun _ _ h=>SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ h);let X:=fun c:Φ=>(y.2 c).choose_spec.choose_spec.choose_spec;let M:Unit⊕(Φ×Fin 4)->lH:=Sum.elim (fun _=>n) fun⟨_,i⟩=>match i with|0|1=>op ⦋1⦌|2|3=>op ⦋2⦌
   obtain⟨d,H,A⟩:=Z M fun
    | .inl ()=>y.1
    | .inr (c,0)=>(y.2 c).choose
    | .inr (c,1)=>(y.2 c).choose_spec.choose
    | .inr (c,2)=>(y.2 c).choose_spec.choose_spec.choose
    | .inr (c,3)=>(X c).choose
   let t:(E.obj d).obj n:=H (.inl ());let U:Φ->(E.obj d) _⦋1⦌:=fun c=>H (.inr (c,0));let V:Φ->(E.obj d) _⦋1⦌:=fun c=>H (.inr (c,1));let F:Φ->(E.obj d) _⦋2⦌:=fun c=>H (.inr (c,2));let G:Φ->(E.obj d) _⦋2⦌:=fun c=>H (.inr (c,3));have C:∀{a b}(g:a⟶b) z,(mI E d).app b ((E.obj d).map g z)=(colimit E).map g ((mI E d).app a z):=fun g z=>kL ((mI E d).naturality g) z;let l:Φ×Fin 6->(E.obj d) _⦋1⦌:=(fun⟨c,r⟩=>match (r:Fin 6) with|0=>(E.obj d).δ 2 (F c)|1=>(E.obj d).δ 0 (F c)|2=>(E.obj d).δ 1 (F c)|3=>(E.obj d).δ 2 (G c)|4=>(E.obj d).δ 0 (G c)|5=>(E.obj d).δ 1 (G c));let o:Φ×Fin 6->(E.obj d) _⦋1⦌:=(fun⟨c,r⟩=>match (r:Fin 6) with|0=>(E.obj d).map c.op t|1=>U c|2=>(E.obj d).σ 0 ((E.obj d).δ 1 ((E.obj d).map c.op t))|3=>V c|4=>(E.obj d).map c.op t|5=>(E.obj d).σ 0 ((E.obj d).δ 0 ((E.obj d).map c.op t)));have bL:∀z:Φ×Fin 6,(mI E d).app _ (l z)=(mI E d).app _ (o z):=fun⟨c,r⟩=>by
    have u:=(X c).choose_spec;dsimp only[SimplicialObject.δ,SimplicialObject.σ] at u;have Q:=(C c.op t).trans (mR ((colimit E).map c.op) (A (.inl ()):_=y.1));have R:=fun(r:Fin 3)=>(C (lF r).op (F c)).trans (mR ((colimit E).map (lF r).op) (A (.inr (c,2))));have S:=fun(r:Fin 3)=>(C (lF r).op (G c)).trans (mR ((colimit E).map (lF r).op) (A (.inr (c,3))));have T:=fun(r:Fin 2)=>(C (lG (0:Fin 1)).op _).trans (mR ((colimit E).map (lG (0:Fin 1)).op) ((C (lF r).op _).trans (mR ((colimit E).map (lF r).op) Q)));fin_cases r;exacts[(R 2).trans (u.1.trans Q.symm),(R 0).trans (u.2.1.trans (A (.inr (c,0))).symm),(R 1).trans (u.2.2.1.trans (T 1).symm),(S 2).trans (u.2.2.2.1.trans (A (.inr (c,1))).symm),(S 0).trans (u.2.2.2.2.1.trans Q.symm),(S 1).trans (u.2.2.2.2.2.trans (T 0).symm)]
   obtain⟨k,f,B⟩:=b2 d l o bL;have v:∀{a b}(g:a⟶b) z,(E.obj k).map g ((E.map f).app a z)=(E.map f).app b ((E.obj d).map g z):=fun g z=>(kL ((E.map f).naturality g) z).symm;refine⟨(mI (E⋙kU) k).app n ⟨(E.map f).app n t,fun c=>⟨(E.map f).app _ (U c),(E.map f).app _ (V c),(E.map f).app _ (F c),(E.map f).app _ (G c),by simpa only[l,o,SimplicialObject.δ,SimplicialObject.σ,v] using B (c,0),by simpa only[l,o,SimplicialObject.δ,SimplicialObject.σ,v] using B (c,1),by simpa only[l,o,SimplicialObject.δ,SimplicialObject.σ,v] using B (c,2),by simpa only[l,o,SimplicialObject.δ,SimplicialObject.σ,v] using B (c,3),by simpa only[l,o,SimplicialObject.δ,SimplicialObject.σ,v] using B (c,4),by simpa only[l,o,SimplicialObject.δ,SimplicialObject.σ,v] using B (c,5)⟩⟩,mw ((mR z6 (N k n _)).trans (((kd (colimit.w E f) n) t).trans (A (.inl ()))))⟩
lemma eN(F:mP)[F.Finite]{J:Type}[SmallCategory J][IsFiltered J](D:J⥤mP):IsIso (colimit.desc (D⋙ihom F) ((ihom F).mapCocone (mb D))):=by
 let q:=colimit.desc (D⋙ihom F) ((ihom F).mapCocone (mb D));rw[NatTrans.isIso_iff_isIso_app]
 intro⟨m⟩
 cases m using lr with|_ d=>
 rw[isIso_iff_bijective];have h:=ld ((evaluation lH (Type 0)).obj (op ⦋d⦌)) (lC (D⋙ihom F));let a:∀W:mP,((ihom F).obj W) _⦋d⦌≃(F⊗Δ[d]⟶W):=fun W=>SSet.yonedaEquiv.symm.trans
  {toFun:=uncurry
   invFun:=curry
   left_inv:=curry_uncurry
   right_inv:=mm}
 have b:∀{wZ v7:mP}(g:wZ⟶v7) (x:((ihom F).obj wZ) _⦋d⦌),a v7 (((ihom F).map g).app (op ⦋d⦌) x)=a wZ x≫g:=fun g x=>by{dsimp[a];rw[<-SSet.yonedaEquiv_symm_comp,<-uncurry_natural_right]}
 have c:∀(j:J) (x:((ihom F).obj (D.obj j)) _⦋d⦌),q.app (op ⦋d⦌) ((mI (D⋙ihom F) j).app (op ⦋d⦌) x)=((ihom F).map (mI D j)).app (op ⦋d⦌) x:=fun j x=>(kd (colimit.ι_desc ((ihom F).mapCocone (mb D)) j) (op ⦋d⦌)) x;have:(F⊗(Δ[d]:mP)).Finite:=inferInstance;refine⟨fun o p u=>?_,fun y=>?_⟩
 · obtain⟨n,e,rfl⟩:=kp h o;obtain⟨wI,f,rfl⟩:=kp h p;have r:a _ e≫mI D n=a _ f≫mI D wI:=by
    rw[<-b,<-b,<-c n e,<-c wI f];exact mR (a _) u
   obtain⟨k,i,l,s⟩:=IsFinitelyPresentable.exists_eq_of_isColimit (lC D) _ _ r;refine(Types.FilteredColimit.isColimit_eq_iff _ h).mpr ⟨k,i,l,(a _).injective ?_⟩
   change a _ (((ihom F).map (D.map i)).app _ e)=a _ (((ihom F).map (D.map l)).app _ f);rw[b,b,s]
 · obtain⟨j,g,t⟩:=exists_hom_of_isColimit (lC D) (a _ y);refine⟨(mI (D⋙ihom F) j).app _ ((a _).symm g),(a _).injective ?_⟩
   rw[c,b,k4];exact t
lemma fS(F:mP)[F.Finite]:ls F:=fun J _ _ D _=>by
 let wW:=colimit.desc (D⋙ihom F⋙kU) (quasicategoryCoreFunctor.mapCocone (mb (D⋙ihom F)));let w5:=quasicategoryCoreFunctor.map (colimit.desc (D⋙ihom F) ((ihom F).mapCocone (mb D)));have:IsIso wW:=eW (D⋙ihom F);have:IsIso (colimit.desc (D⋙ihom F) ((ihom F).mapCocone (mb D))):=eN F D;have:IsIso w5:=inferInstance;have a:mappingCoreComparison F D=wW≫w5:=colimit.hom_ext fun j=>by
  have b:=colimit.ι_desc ((ihom F⋙kU).mapCocone (mb D)) j;have c:=colimit.ι_desc (quasicategoryCoreFunctor.mapCocone (mb (D⋙ihom F))) j;have d:=colimit.ι_desc ((ihom F).mapCocone (mb D)) j;exact b.trans ((mR quasicategoryCoreFunctor.map d.symm).trans ((quasicategoryCoreFunctor.map_comp _ _).trans ((mR (·≫w5) c.symm).trans (ma _ _ _))))
 rw[a];exact aO (wW≫w5)
lemma d7{A B:mP}{f:A⟶B}(k:∀(Q:mP)[Q.Quasicategory],aU ((pre f).app Q)):ls A↔ls B:=by
 have i:∀{J:Type} [SmallCategory J][IsFiltered J] (D:J⥤mP),(∀j:J,(D.obj j).Quasicategory)->∃(b:colimit (D⋙ihom B⋙kU)⟶colimit (D⋙ihom A⋙kU)) (c:lP ((ihom B).obj (colimit D))⟶lP ((ihom A).obj (colimit D))),lo b∧lo c∧mappingCoreComparison B D≫c=b≫mappingCoreComparison A D:=fun D a=>by
  have:(colimit D).Quasicategory:=ff D a;let d:(D⋙ihom B⋙kU)⟶(D⋙ihom A⋙kU):=
   {app:=fun j=>quasicategoryCoreFunctor.map ((pre f).app (D.obj j))
    naturality:=fun _ _ u=>by
     dsimp;rw[<-quasicategoryCoreFunctor.map_comp,<-quasicategoryCoreFunctor.map_comp,NatTrans.naturality]}
  refine⟨colimMap d,quasicategoryCoreFunctor.map ((pre f).app (colimit D)),co
   (dW d fun j=>ct (@k (D.obj j) (a j))),co
    (ct (k (colimit D))),colimit.hom_ext fun j=>?_⟩
  have l:=colimit.ι_desc ((ihom B⋙kU).mapCocone (mb D)) j;have m:=colimit.ι_desc ((ihom A⋙kU).mapCocone (mb D)) j;have n:=ι_colimMap d j;refine kk (ma _ _ _) ((mR (·≫_) l).trans ?_)
  refine(kk (quasicategoryCoreFunctor.map_comp _ _) ((mR quasicategoryCoreFunctor.map (((pre f).naturality (mI D j)).symm)).trans (quasicategoryCoreFunctor.map_comp _ _))).trans ?_
  exact(mR (d.app j≫·) m.symm).trans (kk (ma _ _ _) ((mR (·≫_) n.symm).trans (ma _ _ _)))
 refine⟨fun o J _ _ D a=>?_,fun p J _ _ D a=>?_⟩
 · obtain⟨b,c,g,h,e⟩:=i D a;exact bh h (e▸aZ g (o J D a))
 · obtain⟨b,c,g,h,e⟩:=i D a;exact cm g (e.symm▸aZ (p J D a) h)
def iV(X Y:mP)(y:(X⊗Y) _⦋0⦌):mH (X⊗Y) y≅mH X y.1⊗mH Y y.2 where
 hom:=
  {app:=fun _=>ml fun s=>(⟨s.1.1,mR Prod.fst s.2⟩,⟨s.1.2,mR Prod.snd s.2⟩)
   naturality:=fun _ _ _=>rfl}
 inv:=
  {app:=fun _=>ml fun⟨a,b⟩=>⟨(a.1,b.1),mQ a.2 b.2⟩
   naturality:=fun _ _ _=>rfl}
 hom_inv_id:=rfl
 inv_hom_id:=rfl
lemma cY{K:mP}(σ:K _⦋1⦌):K.map (k7 ⦋0⦌ ⦋1⦌ 0).op σ=K.δ (1:Fin 2) σ:=mR (fun c:⦋0⦌⟶⦋1⦌=>K.map c.op σ)
  (kb (fun a=>by
   have d:a.1<1:=a.2;have b:a=0:=mT (by change a.1=0;omega)
   subst b;rfl))
lemma eJ{K:mP}{k:ℕ}(r:Fin (k+2))(σ:K _⦋k+2⦌):K.map (mt (lF r)).op σ=K.δ r.succ σ:=mR (fun b:⦋k+1⦌⟶⦋k+2⦌=>K.map b.op σ)
  (kb (Fin.cases rfl fun a=>(Fin.succ_succAbove_succ r a).symm))
def ij{K:mP}(y:K _⦋0⦌):(mH K y) _⦋0⦌:=⟨K.σ 0 y,(cY (K.σ 0 y)).trans (kL (K.δ_comp_σ_succ (n:=0) (i:=(0:Fin 1))) y)⟩
lemma gD(K:mP)[K.KanComplex](y:K _⦋0⦌):Fibration (mg K y):=by
 refine(fibration_iff _).mpr ?_
 rw[modelCategoryQuillen.fibrations_eq];intro _ _ _ c;simp only[modelCategoryQuillen.J,iSup_iff] at c;rcases c with⟨m,⟨r⟩⟩;refine⟨fun{u v} sq=>?_⟩
 let fn:∀(j:Fin (m+3)),j≠r.succ->((Δ[m+1]:mP)⟶K):=Fin.cases (fun _=>v) (fun j' M=>k6 (lR (mV r j' (fun h=>M (mR Fin.succ h))≫u):(mH K y) _⦋m⦌).1);have A:∀{k:ℕ}(σ:K _⦋k+1⦌),K.map (coneTailHom ⦋k⦌).op σ=K.δ (0:Fin (k+2)) σ:=fun σ=>mR (fun R:_⟶_=>K.map R.op σ) (kb (fun _=>rfl))
 have L:lD fn:=by
  intro i j Q c s;apply kK;rw[bl,bl];cases i using Fin.cases with
  | zero=>
   obtain⟨j',rfl⟩:=eq_succ_of_ne_zero (Fin.ne_of_gt s);have o:j'≠r:=fun h=>c (mR Fin.succ h);dsimp only[fn,Fin.cases_zero,Fin.cases_succ];rw[k4];have B:=mR lR (mV r j' o≫=sq.w);rw[horn.ι_ι_assoc,bl,<-z1,k5] at B;exact kk B (A _).symm
  | succ i'=>
   obtain⟨j',rfl⟩:=eq_succ_of_ne_zero (Fin.ne_of_gt (zI (Fin.succ_pos i') s));have hir:i'≠r:=fun h=>Q (mR Fin.succ h);have o:j'≠r:=fun h=>c (mR Fin.succ h);have d:i'<j':=Fin.succ_lt_succ_iff.mp s;dsimp only[fn,Fin.cases_succ];rw[k4,k4];cases m with
   | zero=>
    rcases i' with⟨iv,yP⟩;rcases j' with⟨jv,yQ⟩;change iv<2 at yP;change jv<2 at yQ;have:iv<jv:=d;obtain⟨rfl,rfl⟩:iv=0∧jv=1:=by omega
    have a:=(lR (mV r 0 hir≫u):(mH K y) _⦋0⦌).2;have P:=(lR (mV r 1 o≫u):(mH K y) _⦋0⦌).2;exact kk (cY _) (a.trans (kk P (cY _)))
   | succ g=>
    have x:j'≠0:=Fin.ne_of_gt (mi (mx i') d);let e:Fin (g+2):=⟨i'.1,lt_of_lt_of_le d (lO j'.2)⟩;let j0:Fin (g+2):=j'.pred x
    have N:e≤j0:=mc (by
     change i'.1≤j'.1-1;have:i'.1<j'.1:=d;omega)
    have H:e.castSucc=i':=mT rfl;have D:stdSimplex.δ e≫mV r j' o=stdSimplex.δ j0≫mV r i' hir:=by{rw[<-cancel_mono Λ[g+2,r].ι,ma,ma,horn.ι_ι,horn.ι_ι];have O:=stdSimplex.δ_comp_δ.{0} (n:=g) (i:=e) (j:=j0) N;rwa[show j0.succ=j' from mn j' x,H] at O}
    have p:=mR (fun w:Δ[g]⟶mH K y=>(lR w).1) (D=≫u);rw[z1,z1,bl,bl] at p;change K.map (mt (lF e)).op _=K.map (mt (lF j0)).op _ at p;rw[eJ,eJ] at p;have E:j'.succ.pred (l5 j')=j0.succ:=mT (by change j'.1=(j'.1-1)+1;have:i'.1<j'.1:=d;omega);have F:i'.succ.castPred (Fin.ne_of_lt (lt_of_lt_of_le (Fin.succ_lt_succ_iff.mpr d) (my j'.succ)))=e.succ:=mT rfl;rw[E,F];exact p.symm
 obtain⟨q,t⟩:=L.exists_lift_of_kanComplex;have I:K.map (k7 ⦋0⦌ ⦋m+2⦌ 0).op (lR q)=y:=by
  let f:Fin (m+2):=if r=0 then 1 else 0
  have z:f≠r:=by
   dsimp[f];split_ifs with C
   · rw[C];simp
   · exact Ne.symm C
  have G:k7 ⦋0⦌ ⦋m+2⦌ 0=k7 ⦋0⦌ ⦋m+1⦌ 0≫lF f.succ:=kb (fun _=>rfl);rw[G,op_comp,K.map_comp];have a:=mR lR (t f.succ (fun h=>z (l8 h)));rw[bl] at a;dsimp only[fn,Fin.cases_succ] at a;rw[k4] at a;exact(mR (K.map (k7 ⦋0⦌ ⦋m+1⦌ 0).op) a).trans (lR (mV r f z≫u):(mH K y) _⦋m⦌).2
 let b:(mH K y) _⦋m+1⦌:=⟨lR q,I⟩;refine⟨⟨{
  l:=k6 b
  fac_left:=horn.hom_ext' fun j c=>kK (mw (by
   rw[horn.ι_ι_assoc,bl,show lR (k6 b)=b from k4 _ b]
   change K.map (mt (lF j)).op (lR q)=_;rw[eJ];have a:=mR lR (t j.succ (fun h=>c (l8 h)));rw[bl] at a;dsimp only[fn,Fin.cases_succ] at a;rwa[k4] at a))
  fac_right:=kK (by
   rw[k5,show lR (k6 b)=b from k4 _ b]
   change K.map (coneTailHom ⦋m+1⦌).op (lR q)=lR v;rw[A,<-bl];exact mR lR (t 0 (l5 r).symm))}⟩⟩
lemma jy:anodyneExtensions.{0} (stdSimplex.δ (0:Fin 2):Δ[0]⟶Δ[1]):=by
 have b:face.{0} ({(0:Fin 2)} ᶜ:Finset (Fin 2))=Λ[1,(1:Fin 2)]:=mD (SSet.face_le_horn (0:Fin 2) (1:Fin 2) (by simp))
  (by
   refine(horn_eq_iSup.{0} (n:=1) (1:Fin 2)).le.trans (iSup_le fun⟨j,g⟩=>?_)
   fin_cases j
   · exact mU _
   · exact mG (g (Set.mem_singleton 1)))
 let j:(Δ[0]:mP)⟶(Λ[1,(1:Fin 2)]:mP):=
  {app:=fun n=>ml fun x=>⟨(stdSimplex.δ (0:Fin 2)).app n x,by
    rw[<-b,mem_face_iff];intro a;change succAbove (0:Fin 2) ((j7 (mN x)) a)∈_
    simp⟩
   naturality:=fun _ _ _=>rfl}
 have:IsIso j:=⟨
  {app:=fun n=>ml fun _=>mj (k7 n.unop ⦋0⦌ 0)
   naturality:=fun _ _ _=>kQ _ _ fun _=>(bz _).elim _ _},kc (fun n _=>(bz n).elim _ _),kc (fun n y=>mw
     (lu (kb (fun i=>by
      have d:y.1∈(face.{0} ({(0:Fin 2)} ᶜ)).obj n:=by{rw[b];exact y.2}
      rw[mem_face_iff] at d;have c:=d i;simp only[Finset.mem_compl,Finset.mem_singleton] at c;have h:((j7 (mN y.1)) i).1<2:=((j7 (mN y.1)) i).2;have k:((j7 (mN y.1)) i).1≠0:=fun f=>c (mT f);have e:((j7 (mN y.1)) i).1=1:=by omega
      exact mT e.symm))))⟩
 exact comp_mem anodyneExtensions.{0} j Λ[1,(1:Fin 2)].ι (anodyneExtensions.of_isIso j) (anodyneExtensions.horn_ι.{0} (n:=1) (1:Fin 2))
structure au(X:mP) (n:ℕ) where
 ab:Fin (n+1)->Bool
 aa:Fin (n+1)->Fin (n+1)->Bool
 ac:∀i:Fin (n+1),aa i i=ab i
 ad:∀i j:Fin (n+1),aa i j=aa j i
 ae:∀i j k:Fin (n+1),aa i j=true->aa j k=true->aa i k=true
 af:∀i j k:Fin (n+1),i≤j->j≤k->aa i k=true->aa i j=true
 ag:∀(m:ℕ) (φ ψ:Fin (m+1) →o Fin (n+1)),(∀a b:Fin (m+1),aa (φ a) (φ b)=true)->(∀a:Fin (m+1),φ a≤ψ a∧aa (φ a) (ψ a)=false)->X _⦋m⦌
 aj:∀(w8 xV:ℕ)(α:⦋w8⦌⟶⦋xV⦌) (φ ψ:Fin (xV+1) →o Fin (n+1))
  (h₁:∀a b:Fin (xV+1),aa (φ a) (φ b)=true)
  (h₂:∀a:Fin (xV+1),φ a≤ψ a∧aa (φ a) (ψ a)=false),ag w8 (φ.comp α.toOrderHom) (ψ.comp α.toOrderHom)
   (fun a b=>h₁ (α.toOrderHom a) (α.toOrderHom b))
   (fun a=>h₂ (α.toOrderHom a))=X.map α.op (ag xV φ ψ h₁ h₂)
def aq(X:mP):mP where
 obj n:=au X n.unop.len
 map θ:=ml fun s=>
  {ab:=fun i=>s.ab (θ.unop.toOrderHom i)
   aa:=fun i j=>s.aa (θ.unop.toOrderHom i) (θ.unop.toOrderHom j)
   ac:=fun i=>s.ac (θ.unop.toOrderHom i)
   ad:=fun i j=>s.ad (θ.unop.toOrderHom i) (θ.unop.toOrderHom j)
   ae:=fun i j k=>s.ae (θ.unop.toOrderHom i) (θ.unop.toOrderHom j) (θ.unop.toOrderHom k)
   af:=fun _ _ _ h l=>s.af _ _ _ ((j8 θ.unop) h) ((j8 θ.unop) l)
   ag:=fun m d e c b=>s.ag m ((j9 θ.unop) d) ((j9 θ.unop) e) c
    (fun a=>⟨(j8 θ.unop) (b a).1,(b a).2⟩)
   aj:=fun f g o d e c b=>s.aj f g o ((j9 θ.unop) d) ((j9 θ.unop) e) c
    (fun a=>⟨(j8 θ.unop) (b a).1,(b a).2⟩)}
 map_id _:=kQ _ _ fun _=>rfl
 map_comp _ _:=kQ _ _ fun _=>rfl
def cz:mP⥤mP where
 obj:=aq
 map f:=
  {app:=fun _=>ml fun s=>
    {ab:=s.ab
     aa:=s.aa
     ac:=s.ac
     ad:=s.ad
     ae:=s.ae
     af:=s.af
     ag:=fun m c d a b=>f.app (op ⦋m⦌) (s.ag m c d a b)
     aj:=fun e g h c d a b=>(mR (f.app (op ⦋e⦌)) (s.aj e g h c d a b)).trans (kL (f.naturality h.op) (s.ag g c d a b))}
   naturality:=fun _ _ _=>kQ _ _ fun _=>rfl}
 map_id _:=kc (fun _ _=>rfl)
 map_comp _ _:=kc (fun _ _=>rfl)
def ba(X:mP):(aq X) _⦋0⦌ where
 ab _:=false
 aa _ _:=false
 ac _:=rfl
 ad _ _:=rfl
 ae _ _ _ h:=l3 h
 af _ _ _ _ _ h:=l3 h
 ag _ _ _ h₁ _:=mG (l3 (h₁ 0 0))
 aj _ _ _ _ _ h₁ _:=mG (l3 (h₁ 0 0))
def aF(X:mP):(aq X) _⦋0⦌ where
 ab _:=true
 aa _ _:=true
 ac _:=rfl
 ad _ _:=rfl
 ae _ _ _ _ _:=rfl
 af _ _ _ _ _ _:=rfl
 ag _ _ _ _ h₂:=mG (l3 (h₂ 0).2)
 aj _ _ _ _ _ _ h₂:=mG (l3 (h₂ 0).2)
def aC(X:mP):(aq X).Subcomplex where
 obj n:={s:au X n.unop.len |
  (∀i j:Fin (n.unop.len+1),s.ab i=true->s.ab j=true->s.aa i j=true)∧(∀(m:ℕ) (b c a:Fin (m+1) →o Fin (n.unop.len+1)) h₁₁ h₁₂ h₂₁ h₂₂,s.ag m b a h₁₁ h₂₁=s.ag m c a h₁₂ h₂₂)}
 map θ _ hs:=⟨fun i j d e=>hs.1 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j) d e,fun m b c a _ _ _ _=>hs.2 m ((j9 θ.unop) b) ((j9 θ.unop) c)
  ((j9 θ.unop) a) _ _ _ _⟩
def fo(X:mP):mP:=(km
 kY.rlp.llp kY.rlp).Z.obj
 (Arrow.mk (lp X))
def f9(X:mP):X⟶fo X:=(km
 kY.rlp.llp kY.rlp).i.app
 (Arrow.mk (lp X))
instance(X:mP):(fo X).KanComplex:=by
 let p:fo X⟶Δ[0]:=(km kY.rlp.llp kY.rlp).p.app (Arrow.mk (lp X));have:Fibration p:=(fibration_iff p).mpr ((km kY.rlp.llp kY.rlp).hp (Arrow.mk (lp X)));have:(Δ[0]:mP).KanComplex:=eV;exact cO p
lemma f8(X:mP):anodyneExtensions.{0} (f9 X):=by
 rw[anodyneExtensions_eq_llp_rlp];exact(km kY.rlp.llp kY.rlp).hi (Arrow.mk (lp X))
lemma bb{X:mP}{n:ℕ}{s t:au X n}(d:s.ab=t.ab)(c:s.aa=t.aa)(e:∀(m:ℕ) (φ ψ:Fin (m+1) →o Fin (n+1)) h₁ h₂,s.ag m φ ψ h₁ h₂=t.ag m φ ψ (fun a b=>c▸h₁ a b) (fun a=>⟨(h₂ a).1,c▸(h₂ a).2⟩)):s=t:=by
 cases s;cases t;dsimp at d c e;subst d;subst c;congr;funext m φ ψ h₁ h₂;exact e m φ ψ h₁ h₂
lemma av{X:mP}{n:ℕ}(s:au X n){i j:Fin (n+1)}(h:s.aa i j=true):s.ab i=true:=kk (s.ac i) (s.ae i j i h ((s.ad j i).trans h))
lemma bT{X:mP}{n:ℕ}(s:au X n){a wL j:Fin (n+1)}(hb:s.aa a wL=true)(c:a≤j)(d:s.aa a j=false):wL<j:=by
 by_contra h
 have b:j≤ wL:=zJ h;exact l3 (kk (s.af a j wL c b hb) d)
def aG{a b:ℕ}(c:Fin (b+1)):Fin (a+1) →o Fin (b+1):=⟨fun _=>c,fun _ _ _=>mU c⟩
def ay:mP⥤mP where
 obj X:=(aC X:mP)
 map f:=
  {app:=fun n=>ml fun s=>⟨(cz.map f).app n s.1,s.2.1,fun m e g h a b c d=>mR (f.app (op ⦋m⦌)) (s.2.2 m e g h a b c d)⟩
   naturality:=fun _ _ _=>rfl}
 map_id _:=rfl
 map_comp _ _:=rfl
lemma dE{X:mP}{n:ℕ}(s:au X (n+1))(k:Fin (n+1))(F:s.ab k.castSucc=s.ab k.succ)(L:s.ab k.castSucc=true->s.aa k.castSucc k.succ=true)(J:∀(m:ℕ) (w x y z:Fin (m+1) →o Fin (n+2)) x9 xA xB xC,(∀a,(j7 (lG k)) (w a)=(j7 (lG k)) (x a))->(∀a,(j7 (lG k)) (y a)=(j7 (lG k)) (z a))->s.ag m w y x9 xB=s.ag m x z xA xC):s=(aq X).σ k ((aq X).δ k.castSucc s):=by
 let c:Fin (n+2) →o Fin (n+2):=(j9 (lF k.castSucc)) (j7 (lG k));have G:∀i:Fin (n+2),c i=if i=k.castSucc then k.succ else i:=by
  intro⟨iv,hiv⟩;change iv<n+2 at hiv
  change k.castSucc.succAbove (k.predAbove ⟨iv,hiv⟩)=_;by_cases H:iv<k.1
  · have D:(⟨iv,hiv⟩:Fin (n+2))<k.castSucc:=H;rw[zN (ne_of_lt D),kR _ _ (zI D k.castSucc_lt_succ),kF _ _ (by exact H)];exact mT rfl
  · by_cases M:iv=k.1
    · have K:(⟨iv,hiv⟩:Fin (n+2))=k.castSucc:=mT M
      rw[K,zM rfl];have N:k.predAbove k.castSucc=k:=mT (by
       rw[kR _ _ k.castSucc_lt_succ];rfl)
      rw[N,kG _ _ (mU _)]
    · have p:k.castSucc<(⟨iv,hiv⟩:Fin (n+2)):=by change k.1< iv;omega
      rw[zN (ne_of_gt p),kH _ _ p,kG _ _ (by change k.1≤ iv-1;omega)];exact mT (by change(iv-1)+1=iv;have:k.1< iv:=p;omega)
 have I:∀i,s.ab (c i)=s.ab i:=fun i=>by
  rw[G i];by_cases h:i=k.castSucc
  · subst h;rw[zM rfl];exact F.symm
  · rw[zN h]
 have A:∀i j,s.aa (c i) j=s.aa i j:=fun i j=>by
  rw[G i];by_cases h:i=k.castSucc
  · subst h;rw[zM rfl];by_cases r:s.ab k.castSucc=true
    · have C:=L r;cases d:s.aa k.succ j<;>cases e:s.aa k.castSucc j
      · rfl
      · exact mW (s.ae _ _ _ ((s.ad _ _).trans C) e) (by simp[d])
      · exact mW (s.ae _ _ _ C d) (by simp[e])
      · rfl
    · have E:s.ab k.succ=false:=k9 (F▸r);have d:s.aa k.succ j=false:=k9 fun q=>by rw[av s q] at E;cases E
      have e:s.aa k.castSucc j=false:=k9 fun q=>r (av s q);exact d.trans e.symm
  · rw[zN h]
 have g:∀i j,s.aa (c i) (c j)=s.aa i j:=fun i j=>(A i (c j)).trans ((s.ad i (c j)).trans ((A j i).trans (s.ad j i)));have v:∀i,(j7 (lG k)) (c i)=(j7 (lG k)) i:=fun i=>mR (fun f:⦋n⦌⟶⦋n⦌=>j7 f ((j7 (lG k)) i)) (kB (i:=k));exact bb (y0 fun i=>(I i).symm) (y0 fun i=>y0 fun j=>(g i j).symm) fun m t u B l=>J m t (c.comp t) u (c.comp u) B (fun a b=>(g _ _).trans (B a b)) l (fun a=>⟨c.monotone (l a).1,(g _ _).trans (l a).2⟩) (fun a=>(v (t a)).symm) (fun a=>(v (u a)).symm)
def fs(X:mP):au X 1 where
 ab i:=if i.1=0 then false else true
 aa i j:=if i.1=1∧j.1=1 then true else false
 ac:=fun⟨a,c⟩=>by change a<2 at c;interval_cases a<;>rfl
 ad:=fun⟨a,c⟩ ⟨jv,hj⟩=>by
  change a<2 at c;change jv<2 at hj;interval_cases a<;>interval_cases jv<;>rfl
 ae:=fun⟨a,c⟩ ⟨jv,hj⟩ ⟨kv,hk⟩ h1 h2=>by
  change a<2 at c;change jv<2 at hj;change kv<2 at hk;interval_cases a<;>interval_cases jv<;>interval_cases kv <;>
   first|rfl|exact mG (ly h1) |
    exact mG (ly h2)
 af:=fun⟨a,c⟩ ⟨jv,hj⟩ ⟨kv,hk⟩ h1 h2 h3=>by
  change a<2 at c;change jv<2 at hj;change kv<2 at hk;change a≤jv at h1;change jv≤kv at h2;interval_cases a<;>interval_cases jv<;>interval_cases kv <;>
   first|rfl|omega|cases h3
 ag _ φ ψ h₁ h₂:=mG (by
  have d:(φ 0).1=1:=by{have:=h₁ 0 0;dsimp at this;split_ifs at this with h;exact h.1}
  have f:(φ 0).1≤(ψ 0).1:=(h₂ 0).1;have e:(ψ 0).1=1:=by have:=(ψ 0).2;omega
  have b:=(h₂ 0).2;dsimp at b;rw[zM ⟨d,e⟩] at b;cases b)
 aj _ _ _ φ ψ h₁ h₂:=mG (by
  have d:(φ 0).1=1:=by{have:=h₁ 0 0;dsimp at this;split_ifs at this with h;exact h.1}
  have e:(ψ 0).1=1:=by have:(φ 0).1≤(ψ 0).1:=(h₂ 0).1;have:=(ψ 0).2;omega
  have b:=(h₂ 0).2;dsimp at b;rw[zM ⟨d,e⟩] at b;cases b)
def jT{d m:ℕ}(ψ:Fin (m+1) →o Fin (d+2))(e:∀a,1≤(ψ a).1):⦋m⦌⟶⦋d⦌:=k3 ⟨fun a=>⟨(ψ a).1-1,show(ψ a).1-1<d+1 by have:=(ψ a).2;have:=e a;omega⟩,fun a b c=>by change(ψ a).1-1≤(ψ b).1-1;have:(ψ a).1≤(ψ b).1:=ψ.monotone c;omega⟩
def cV{X:mP}{d:ℕ}(σ:X _⦋d⦌):au X (d+1) where
 ab i:=if i.1=0 then true else false
 aa i j:=if i.1=0∧j.1=0 then true else false
 ac i:=by by_cases h:i.1=0<;>simp[h]
 ad i j:=by by_cases g:i.1=0<;>by_cases c:j.1=0<;>simp[g,c]
 ae i j k h1 h2:=by
  split_ifs at h1 with a;split_ifs at h2 with b;exact zM ⟨a.1,b.2⟩
 af i j k yR yS h:=by
  split_ifs at h with a
  have c:j.1=0:=by have:j.1≤k.1:=yS;omega
  exact zM ⟨a.1,c⟩
 ag m φ ψ h₁ h₂:=X.map (jT ψ fun a=>by
  have e:(φ a).1=0:=by have:=h₁ a a;split_ifs at this with h;exact h.1
  by_contra l;have f:(ψ a).1=0:=by omega
  have:=(h₂ a).2;rw[zM ⟨e,f⟩] at this;cases this).op σ
 aj _ _ α _ _ _ _:=by rw[<-z3,<-X.map_comp];rfl
def jU{d m:ℕ}(ψ:Fin (m+1) →o Fin (d+3))(e:∀a,2≤(ψ a).1):⦋m⦌⟶⦋d⦌:=k3 ⟨fun a=>⟨(ψ a).1-2,show(ψ a).1-2<d+1 by have:=(ψ a).2;have:=e a;omega⟩,fun a b c=>by change(ψ a).1-2≤(ψ b).1-2;have:(ψ a).1≤(ψ b).1:=ψ.monotone c;omega⟩
def cT{X:mP}{d:ℕ}(σ:X _⦋d⦌):au X (d+2) where
 ab i:=if i.1=1 then true else false
 aa i j:=if i.1=1∧j.1=1 then true else false
 ac i:=by by_cases h:i.1=1<;>simp[h]
 ad i j:=by by_cases g:i.1=1<;>by_cases c:j.1=1<;>simp[g,c]
 ae i j k h1 h2:=by
  split_ifs at h1 with a;split_ifs at h2 with b;exact zM ⟨a.1,b.2⟩
 af i j k yR yS h:=by
  split_ifs at h with a
  have c:j.1=1:=by have:i.1≤j.1:=yR;have:j.1≤k.1:=yS;omega
  exact zM ⟨a.1,c⟩
 ag m φ ψ h₁ h₂:=X.map (jU ψ fun a=>by
  have e:(φ a).1=1:=by have:=h₁ a a;split_ifs at this with h;exact h.1
  have l:(φ a).1≤(ψ a).1:=(h₂ a).1;by_contra n;have f:(ψ a).1=1:=by omega
  have:=(h₂ a).2;rw[zM ⟨e,f⟩] at this;cases this).op σ
 aj _ _ α _ _ _ _:=by rw[<-z3,<-X.map_comp];rfl
lemma jg{X:mP}{d:ℕ}(σ:X _⦋d⦌):cV σ∈(aC X).obj (op ⦋d+1⦌):=⟨fun i j c e=>by
  change(if i.1=0 then true else false)=true at c;change(if j.1=0 then true else false)=true at e;split_ifs at c with a;split_ifs at e with b
  exact zM ⟨a,b⟩,fun _ _ _ _ _ _ _ _=>rfl⟩
lemma je{X:mP}{d:ℕ}(σ:X _⦋d⦌):cT σ∈(aC X).obj (op ⦋d+2⦌):=⟨fun i j c e=>by
  change(if i.1=1 then true else false)=true at c;change(if j.1=1 then true else false)=true at e;split_ifs at c with a;split_ifs at e with b
  exact zM ⟨a,b⟩,fun _ _ _ _ _ _ _ _=>rfl⟩
def cj(p d:ℕ):Fin (d+1) →o Fin (d+p+1):=⟨fun a=>⟨a.1+p,by omega⟩,fun _ _ h=>ln h p⟩
lemma jh{X:mP}{d:ℕ}(σ:X _⦋d⦌):(cV σ).ag d (aG 0) (cj 1 d) (fun _ _=>rfl) (fun a=>⟨mx _,zN (t:=true) fun h:(0:ℕ)=0∧a.1+1=0=>by omega⟩)=σ:=(mR (fun f:⦋d⦌⟶⦋d⦌=>X.map f.op σ)
  (kb (fun _=>rfl))).trans (kL (X.map_id _) σ)
lemma ji{X:mP}{d:ℕ}(σ:X _⦋d⦌):(cT σ).ag d (aG ⟨1,by omega⟩) (cj 2 d) (fun _ _=>rfl) (fun a=>⟨show 1≤a.1+2 by omega,zN (t:=true) fun h:(1:ℕ)=1∧a.1+2=1=>by omega⟩)=σ:=(mR (fun f:⦋d⦌⟶⦋d⦌=>X.map f.op σ)
  (kb (fun _=>rfl))).trans (kL (X.map_id _) σ)
def dQ{b c:ℕ}(a:⦋b⦌⟶⦋c⦌):⦋b+1⦌⟶⦋c+1⦌:=k3 ⟨fun i=>if f:i.1=0 then 0
 else
  let d:Fin (b+1):=⟨i.1-1,by have:i.1<b+2:=i.2;omega⟩
  ⟨(j7 a d).1+1,show(j7 a d).1+1<c+2 by have:(j7 a d).1<c+1:=(j7 a d).2;omega⟩,fun i j e=>by
  have:i.1≤j.1:=e;dsimp only;split_ifs with f g g
  · exact mU 0
  · exact mx _
  · omega
  · exact Nat.succ_le_succ ((j8 a) (by change i.1-1≤j.1-1;omega))⟩
def dP{c a:ℕ}(b:⦋c⦌⟶⦋a⦌):⦋c+2⦌⟶⦋a+2⦌:=k3 ⟨fun i=>if f:i.1≤1 then ⟨i.1,show i.1<a+3 by omega⟩
 else
  let d:Fin (c+1):=⟨i.1-2,by have:i.1<c+3:=i.2;omega⟩
  ⟨(j7 b d).1+2,show(j7 b d).1+2<a+3 by have:(j7 b d).1<a+1:=(j7 b d).2;omega⟩,fun i j e=>by
  have:i.1≤j.1:=e;dsimp only;split_ifs with f g g
  · exact this
  · change i.1≤_+2;omega
  · omega
  · exact ln ((j8 b) (by change i.1-2≤j.1-2;omega)) 2⟩
lemma ig{X:mP}{k d:ℕ}(b:⦋k⦌⟶⦋d⦌)(σ:X _⦋d⦌):cV (X.map b.op σ)=(aq X).map (dQ b).op (cV σ):=by
 have n:∀x:Fin (k+2),((j7 (dQ b)) x).1=0↔x.1=0:=fun x=>by
  change(if r:x.1=0 then (0:Fin (d+2)) else ⟨_,_⟩).1=0↔x.1=0;by_cases e:x.1=0
  · rw[zO e];exact⟨fun _=>e,fun _=>rfl⟩
  · rw[zP e];exact⟨fun h=>mG (Nat.succ_ne_zero _ h),fun h=>mG (e h)⟩
 refine bb (y0 fun i=>by
  change(if i.1=0 then true else false)=if((j7 (dQ b)) i).1=0 then true else false
  simp only[n])
  (y0 fun i=>y0 fun j=>by
   change(if i.1=0∧j.1=0 then true else false)=if((j7 (dQ b)) i).1=0∧((j7 (dQ b)) j).1=0
    then true else false
   simp only[n])
  fun m o c _ l=>?_
 refine kk (kL (X.map_comp b.op _) σ) (mR (fun f:⦋m⦌⟶⦋d⦌=>X.map f.op σ) (kb (fun a=>mT ?_)))
 have p:(c a).1≠0:=fun q=>by{have g:=(l a).2;change(if(o a).1=0∧(c a).1=0 then true else false)=false at g;have s:(o a).1≤(c a).1:=(l a).1;rw[zM ⟨by omega,q⟩] at g;cases g}
 change(j7 b ⟨(c a).1-1,_⟩).1=((if r:(c a).1=0 then (0:Fin (d+2)) else ⟨(j7 b ⟨(c a).1-1,_⟩).1+1,_⟩).1-1);rw[zP p];rfl
lemma ii{X:mP}{k d:ℕ}(b:⦋k⦌⟶⦋d⦌)(σ:X _⦋d⦌):cT (X.map b.op σ)=(aq X).map (dP b).op (cT σ):=by
 have o:∀x:Fin (k+3),((j7 (dP b)) x).1=1↔x.1=1:=fun x=>by
  change(if t:x.1≤1 then (⟨x.1,_⟩:Fin (d+3)) else ⟨_,_⟩).1=1↔x.1=1;by_cases p:x.1≤1
  · rw[zO p]
  · rw[zP p];exact⟨fun h=>by dsimp at h;omega,fun h=>by omega⟩
 refine bb (y0 fun i=>by
  change(if i.1=1 then true else false)=if((j7 (dP b)) i).1=1 then true else false
  simp only[o])
  (y0 fun i=>y0 fun j=>by
   change(if i.1=1∧j.1=1 then true else false)=if((j7 (dP b)) i).1=1∧((j7 (dP b)) j).1=1
    then true else false
   simp only[o])
  fun m e c r l=>?_
 refine kk (kL (X.map_comp b.op _) σ) (mR (fun f:⦋m⦌⟶⦋d⦌=>X.map f.op σ) (kb (fun a=>mT ?_)))
 have q:¬(c a).1≤1:=fun v=>by
  have n:=r a a;change(if(e a).1=1∧(e a).1=1 then true else false)=true at n;have s:(e a).1=1:=by split_ifs at n with h;exact h.1
  have u:(e a).1≤(c a).1:=(l a).1;have g:=(l a).2;change(if(e a).1=1∧(c a).1=1 then true else false)=false at g;rw[zM ⟨s,by omega⟩] at g;cases g
 change(j7 b ⟨(c a).1-2,_⟩).1=((if t:(c a).1≤1 then (⟨(c a).1,_⟩:Fin (d+3))
   else ⟨(j7 b ⟨(c a).1-2,_⟩).1+2,_⟩).1-2)
 rw[zP q];dsimp;omega
lemma cy{X:mP}{d:ℕ}(σ:X _⦋d⦌):cV σ∈(aq X).nonDegenerate (d+1)↔σ∈X.nonDegenerate d:=by
 refine Iff.trans (not_congr ((aq X).mem_degenerate_iff (cV σ))) (Iff.trans (not_congr ⟨fun⟨m,J,c,r,e,h⟩=>?_,fun⟨m,J,s,A,e,h⟩=>⟨m+1,by omega,dQ s,?_,cV e,by rw[<-h,ig]⟩⟩)
  (not_congr (X.mem_degenerate_iff σ)).symm)
 · rw[kq] at r;have n:(j7 c 0).1=0:=by{obtain⟨i,f⟩:=r 0;have p:(j7 c 0).1≤(j7 c i).1:=(j8 c) (mx i);rw[f] at p;exact eq_zero_of_le_zero p}
   have v:e.ab 0=true:=by{have B:=mR (fun u=>u.ab 0) h;change e.ab (j7 c 0)=true at B;rwa[show(j7 c) 0=0 from mT n] at B}
   have t:∀a:Fin (d+1),1≤(j7 c a.succ).1:=fun a=>by
    by_contra M
    have l:=mR (fun u=>u.ab a.succ) h;change e.ab (j7 c a.succ)=false at l;rw[show(j7 c) a.succ=0 from mT (show(j7 c a.succ).1=0 by omega),v] at l;cases l
   obtain⟨q,rfl⟩:∃q,m=q+1:=⟨m-1,by have L:=t 0;have I:(j7 c (0:Fin (d+1)).succ).1<m+1:=(j7 c _).2;omega⟩
   let γ:⦋d⦌⟶⦋q⦌:=k3 ⟨fun a=>⟨(j7 c a.succ).1-1,Nat.sub_lt_right_of_lt_add (t a) (show(j7 c a.succ).1<q+1+1 from (j7 c a.succ).2)⟩,fun a b g=>by
    have p:(j7 c a.succ).1≤(j7 c b.succ).1:=(j8 c) (kT g);exact lg p 1⟩
   have H:Epi γ:=by
    rw[kq];intro j;obtain⟨i,f⟩:=r j.succ;cases i using Fin.cases with
    | zero=>have:0=j.1+1:=kk n (mR Fin.val f);omega
    | succ a=>
     exact⟨a,mT (by
     have:(j7 c a.succ).1=j.1+1:=mR Fin.val f
     show(j7 c a.succ).1-1=j.1;omega)⟩
   have E:∀k:Fin (q+1),e.aa 0 k.succ=false:=fun k=>by
    obtain⟨i,f⟩:=r k.succ;cases i using Fin.cases with
    | zero=>have:0=k.1+1:=kk n (mR Fin.val f);omega
    | succ a=>
     have l:=mR (fun u=>u.ab a.succ) h;change e.ab (j7 c a.succ)=false at l;rw[f] at l;exact k9 fun K=>l3 (kk l (av e ((e.ad _ _).trans K)))
   refine⟨q,by
    omega,γ,H,e.ag q (aG 0)
    ⟨Fin.succ,fun _ _ g=>kT g⟩
    (fun _ _=>(e.ac 0).trans v) (fun k=>⟨mx _,E k⟩),?_⟩
   have D:e.ag d (aG (j7 c 0)) ⟨fun a=>j7 c a.succ,fun _ _ g=>(j8 c) (kT g)⟩ (fun _ _=>by
    rw[show(j7 c) 0=0 from mT n];exact(e.ac 0).trans v)
    (fun a=>⟨(j8 c) (mx _),mR (fun u=>u.aa 0 a.succ) h⟩)=σ:=by
    have:∀(u:au X (d+1)) (C:u=cV σ),u.ag d (aG 0) ⟨Fin.succ,fun _ _ g=>kT g⟩ (fun _ _=>by rw[C];rfl) (fun _=>⟨mx _,by rw[C];rfl⟩)=σ:=by{rintro _ rfl;exact jh σ}
    exact this _ h
   have G:∀(w x y z:Fin (d+1) →o Fin (q+2)) (wA wP wQ wR),w=x->y=z->e.ag d w y wA wQ=e.ag d x z wP wR:=by{rintro _ _ _ _ _ _ _ _ rfl rfl;rfl}
   refine kk (e.aj d q γ (aG 0) _ _ _) (zZ ?_ D)
   exact G _ _ _ _ _ _ _ _ (ka (fun _=>mT n.symm)) (ka (fun a=>mT (lA (t a))))
 · rw[kq] at A ⊢;intro j;have N:j.1<m+2:=j.2;by_cases F:j.1=0
   · exact⟨0,mT F.symm⟩
   · obtain⟨i,f⟩:=A ⟨j.1-1,show j.1-1<m+1 by omega⟩
     exact⟨i.succ,mT (by
      have:((j7 (dQ s)) i.succ).1=(j7 s i).1+1:=rfl;have I:(j7 s i).1=j.1-1:=mR Fin.val f;exact this.trans (by omega))⟩
lemma cx{X:mP}{d:ℕ}(σ:X _⦋d⦌):cT σ∈(aq X).nonDegenerate (d+2)↔σ∈X.nonDegenerate d:=by
 refine Iff.trans (not_congr ((aq X).mem_degenerate_iff (cT σ))) (Iff.trans (not_congr ⟨fun⟨m,Y,e,v,f,w⟩=>?_,fun⟨m,Y,B,L,f,w⟩=>⟨m+2,by omega,dP B,?_,cT f,by rw[<-w,ii]⟩⟩)
  (not_congr (X.mem_degenerate_iff σ)).symm)
 · rw[kq] at v;have p:∀a:Fin (d+3),f.ab (j7 e a)=(cT σ).ab a:=fun a=>mR (fun u=>u.ab a) w
   have C:(j7 e 0).1=0:=by{obtain⟨i,h⟩:=v 0;have r:(j7 e 0).1≤(j7 e i).1:=(j8 e) (mx i);rw[h] at r;exact eq_zero_of_le_zero r}
   have ar:1≤m:=by
    by_contra A
    have y:=p 0;have h1:=p 1;have:(j7 e 1).1<m+1:=(j7 e 1).2;rw[show(j7 e) 1=j7 e 0 from mT (by omega)] at h1;exact l3 (kk y h1)
   have s:(j7 e 1).1=1:=by
    have ak:(j7 e 1).1≠0:=fun A=>by{have y:=p 0;have h1:=p 1;rw[show(j7 e) 1=j7 e 0 from mT (A.trans C.symm)] at h1;exact l3 (kk y h1)}
    have ai:¬2≤(j7 e 1).1:=fun A=>by
     obtain⟨i,h⟩:=v ⟨1,show 1<m+1 by omega⟩;by_cases O:i.1=0
     · have:0=1:=kk C ((mR (fun x=>(j7 e x).1) (mT O:i=0).symm).trans (mR Fin.val h));omega
     · have r:(j7 e 1).1≤(j7 e i).1:=(j8 e) (mc (show 1≤ i.1 by omega));have:(j7 e i).1=1:=mR Fin.val h;omega
    omega
   have g:∀a:Fin (d+1),a.1+2<d+3:=fun a=>by have:=a.2;omega
   have D:∀a:Fin (d+1),2≤(j7 e ⟨a.1+2,g a⟩).1:=fun a=>by
    have r:1≤(j7 e ⟨a.1+2,g a⟩).1:=by{have h':(j7 e 1).1≤(j7 e ⟨a.1+2,g a⟩).1:=(j8 e) (mc (show(1:Fin (d+3)).1≤a.1+2 from show 1≤a.1+2 by omega));omega}
    by_contra A
    have z:=p ⟨a.1+2,g a⟩;have W:j7 e ⟨a.1+2,g a⟩=j7 e 1:=mT (by show _=_;rw[s];omega);rw[W,p 1] at z;exact l3 z
   obtain⟨q,rfl⟩:∃q,m=q+2:=⟨m-2,by
    have h1:=D 0;have V:(j7 e ⟨(0:Fin (d+1)).1+2,g 0⟩).1<m+1:=(j7 e _).2;omega⟩
   have t:∀k:Fin (q+1),k.1+2<q+3:=fun k=>by have:=k.2;omega
   let n:Fin (q+3):=⟨1,show 1<q+3 by omega⟩;have E:f.ab n=true:=by{have h1:=p 1;rwa[show(j7 e) 1=n from mT s] at h1}
   let γ:⦋d⦌⟶⦋q⦌:=k3 ⟨fun a=>⟨(j7 e ⟨a.1+2,g a⟩).1-2,Nat.sub_lt_right_of_lt_add (D a) (show(j7 e ⟨a.1+2,g a⟩).1<q+1+2 from (j7 e ⟨a.1+2,g a⟩).2)⟩,fun a b l=>by
    have r:(j7 e ⟨a.1+2,g a⟩).1≤(j7 e ⟨b.1+2,g b⟩).1:=(j8 e) (mc (ln l 2));exact lg r 2⟩
   have F:∀(k:Fin (q+1)) (i:Fin (d+3)),(j7 e i).1=k.1+2->2≤ i.1:=fun k i h=>by
    by_contra A
    rcases(show i.1=0∨i.1=1 by omega) with y|h1
    · have:0=k.1+2:=kk C ((mR (fun x=>(j7 e x).1) (mT y:i=0).symm).trans h);omega
    · have:1=k.1+2:=kk s ((mR (fun x=>(j7 e x).1) (mT h1:i=1).symm).trans h);omega
   have U:Epi γ:=by
    rw[kq];intro j;obtain⟨i,h⟩:=v ⟨j.1+2,t j⟩;have R:(j7 e i).1=j.1+2:=mR Fin.val h;have P:=F j i R;have Q:i.1<d+3:=i.2;refine⟨⟨i.1-2,show i.1-2<d+1 by omega⟩,mT ?_⟩
    show(j7 e ⟨i.1-2+2,_⟩).1-2=j.1;rw[show(⟨i.1-2+2,_⟩:Fin (d+3))=i from mT (show i.1-2+2=i.1 by omega)];omega
   have K:∀k:Fin (q+1),f.aa n ⟨k.1+2,t k⟩=false:=fun k=>by{obtain⟨i,h⟩:=v ⟨k.1+2,t k⟩;have P:=F k i (mR Fin.val h);have z:=p i;rw[h,show(cT σ).ab i=false from zN (by omega)] at z;exact k9 fun Z=>l3 (kk z (av f ((f.ad _ _).trans Z)))}
   refine⟨q,by
    omega,γ,U,f.ag q (aG n)
    ⟨fun k=>⟨k.1+2,t k⟩,fun _ _ l=>mc (ln l 2)⟩
    (fun _ _=>(f.ac n).trans E)
    (fun k=>⟨mc (show 1≤k.1+2 by omega),K k⟩),?_⟩
   have N:f.ag d (aG (j7 e 1)) ⟨fun a=>j7 e ⟨a.1+2,g a⟩,fun _ _ l=>(j8 e) (mc (ln l 2))⟩ (fun _ _=>by
    rw[show(j7 e) 1=n from mT s];exact(f.ac n).trans E)
    (fun a=>⟨(j8 e) (mc (show 1≤a.1+2 by omega)),(mR (fun u=>u.aa 1 ⟨a.1+2,g a⟩) w).trans (show(if 1=1∧a.1+2=1 then true else false)=false from zN (by omega))⟩)
    =σ:=by
    have:∀(u:au X (d+2)) (M:u=cT σ),u.ag d (aG ⟨1,show 1<d+3 by omega⟩)
     ⟨fun a=>⟨a.1+2,g a⟩,fun _ _ l=>mc (ln l 2)⟩
     (fun _ _=>by rw[M];rfl)
     (fun a=>⟨mc (show 1≤a.1+2 by omega),by rw[M];exact(zN (fun c:(1:ℕ)=1∧a.1+2=1=>by omega):(if(1:ℕ)=1∧a.1+2=1 then true else false)=false)⟩)=σ:=by
     rintro _ rfl;exact ji σ
    exact this ((aq X).map e.op f) w
   have T:∀(G H I J:Fin (d+1) →o Fin (q+3)) (wA wP wQ wR),G=H->I=J->f.ag d G I wA wQ=f.ag d H J wP wR:=by{rintro _ _ _ _ _ _ _ _ rfl rfl;rfl}
   exact(kk (f.aj d q γ (aG n) ⟨fun k=>⟨k.1+2,t k⟩,fun _ _ l=>mc (ln l 2)⟩ (fun _ _=>(f.ac n).trans E) (fun k=>⟨mc (show 1≤k.1+2 by omega),K k⟩)) (T _ (aG (j7 e 1)) _ ⟨fun a=>j7 e ⟨a.1+2,g a⟩,fun _ _ l=>(j8 e) (mc (ln l 2))⟩ _ _ _ _ (ka (fun _=>mT s.symm)) (ka (fun a=>mT (lA (D a)))))).trans N
 · rw[kq] at L ⊢;intro j;have hj:j.1<m+3:=j.2;by_cases S:j.1≤1
   · refine⟨⟨j.1,show j.1<d+3 by omega⟩,mT ?_⟩
     change(if h:j.1≤1 then (⟨j.1,_⟩:Fin (m+3)) else _).1=j.1;rw[zO S]
   · obtain⟨i,h⟩:=L ⟨j.1-2,show j.1-2<m+1 by omega⟩;have Q:i.1<d+1:=i.2;refine⟨⟨i.1+2,show i.1+2<d+3 by omega⟩,mT ?_⟩
     have h1:((j7 (dP B)) ⟨i.1+2,show i.1+2<d+3 by omega⟩).1=(j7 B i).1+2:=rfl;have V:(j7 B i).1=j.1-2:=mR Fin.val h;exact h1.trans (by omega)
lemma c8{X:mP}{n:ℕ}(s:au X n)(g:s∈(aC X).obj (op ⦋n⦌))(ak:s∈(aq X).nonDegenerate n):(∃h:n=0,h▸s=ba X)∨(∃h:n=0,h▸s=aF X)∨(∃h:n=1,h▸s=fs X)∨(∃(d:ℕ) (h:n=d+1) (σ:X.nonDegenerate d),h▸s=cV σ.1)∨(∃(d:ℕ) (h:n=d+2) (σ:X.nonDegenerate d),h▸s=cT σ.1):=by
 have P:∀{m:ℕ}(h:n=m+1) (k:Fin (m+1)),(h▸s:au X (m+1))≠ (aq X).σ k ((aq X).δ k.castSucc (h▸s)):=by{rintro m rfl k xK;exact((kn _ _).mp ak) ⟨m,lS m,lG k,_,xK.symm⟩}
 by_cases a1:∃i:Fin (n+1),s.ab i=true
 · have v:∀i j:Fin (n+1),s.ab i=true->s.ab j=true->i=j:=by
    intro i j T U;by_contra bL;rcases lt_or_gt_of_ne bL with xJ|xJ
    · rcases n with _|m; · omega
      let k:Fin (m+1):=⟨i.1,by omega⟩;have w:s.ab k.succ=true:=av s ((s.ad k.succ i).trans (s.af i k.succ j (mc (mC i.1)) (mc xJ) (g.1 i j T U)));have Z:s.aa k.castSucc k.succ=true:=g.1 _ _ T w;refine P rfl k (dE s k (T.trans w.symm) (fun _=>Z) fun q C D b ψ₂ A B t u _ F=>?_)
      have H:b=ψ₂:=ka (fun a=>by
       have L:k.succ<b a:=bT s (g.1 _ _ (av s (A a a)) w) (t a).1 (t a).2;have M:k.succ<ψ₂ a:=bT s (g.1 _ _ (av s (B a a)) w) (u a).1 (u a).2;have p:(k.predAbove (b a)).1=(k.predAbove (ψ₂ a)).1:=mR Fin.val (F a);rw[kH _ _ (zI k.castSucc_lt_succ L),kH _ _ (zI k.castSucc_lt_succ M)] at p;change(b a).1-1=(ψ₂ a).1-1 at p;exact mT (by
        have:k.1+1<(b a).1:=L;have:k.1+1<(ψ₂ a).1:=M;omega))
      subst H;exact g.2 q C D b A B t u
    · rcases n with _|m; · omega
      let k:Fin (m+1):=⟨j.1,by omega⟩;have w:s.ab k.succ=true:=av s ((s.ad k.succ j).trans (s.af j k.succ i (mc (mC j.1)) (mc xJ) (g.1 j i U T)));have Z:s.aa k.castSucc k.succ=true:=g.1 _ _ U w;refine P rfl k (dE s k (U.trans w.symm) (fun _=>Z) fun q C D b ψ₂ A B t u _ F=>?_)
      have H:b=ψ₂:=ka (fun a=>by
       have L:k.succ<b a:=bT s (g.1 _ _ (av s (A a a)) w) (t a).1 (t a).2;have M:k.succ<ψ₂ a:=bT s (g.1 _ _ (av s (B a a)) w) (u a).1 (u a).2;have p:(k.predAbove (b a)).1=(k.predAbove (ψ₂ a)).1:=mR Fin.val (F a);rw[kH _ _ (zI k.castSucc_lt_succ L),kH _ _ (zI k.castSucc_lt_succ M)] at p;change(b a).1-1=(ψ₂ a).1-1 at p;exact mT (by
        have:k.1+1<(b a).1:=L;have:k.1+1<(ψ₂ a).1:=M;omega))
      subst H;exact g.2 q C D b A B t u
   obtain⟨w1,r⟩:=a1;have b2:w1.1≤1:=by
    by_contra f
    rcases n with _|m; · omega
    have h0:s.ab (0:Fin (m+1)).castSucc=false:=k9 fun h=>by have p:=mR Fin.val (v _ _ h r);dsimp at p;omega
    have h1:s.ab (0:Fin (m+1)).succ=false:=k9 fun h=>by{have p:1=w1.1:=mR Fin.val (v _ _ h r);omega}
    refine P rfl 0 (dE s 0 (h0.trans h1.symm) (fun h=>by rw[h0] at h;cases h) fun q C D b ψ₂ A B t u _ F=>?_)
    have H:b=ψ₂:=ka (fun a=>by
     have b0:w1=C a:=v _ _ r (av s (A a a));have b1:w1=D a:=v _ _ r (av s (B a a))
     have ar:(0:Fin (m+1)).castSucc<b a:=by{have N:(C a).1≤(b a).1:=(t a).1;rw[<-b0] at N;change 0<(b a).1;omega}
     have a0:(0:Fin (m+1)).castSucc<ψ₂ a:=by{have N:(D a).1≤(ψ₂ a).1:=(u a).1;rw[<-b1] at N;change 0<(ψ₂ a).1;omega}
     have p:(predAbove 0 (b a)).1=(predAbove 0 (ψ₂ a)).1:=mR Fin.val (F a);rw[kH _ _ ar,kH _ _ a0] at p;change(b a).1-1=(ψ₂ a).1-1 at p;exact mT (by have:0<(b a).1:=ar;have:0<(ψ₂ a).1:=a0;omega))
    subst H;exact g.2 q C D b A B t u
   have c:∀i j,s.aa i j=if i=w1∧j=w1 then true else false:=fun i j=>by
    by_cases h:i=w1∧j=w1
    · rw[zM h,h.1,h.2,s.ac];exact r
    · rw[zN h];apply k9;intro f;exact h ⟨v _ _ (av s f) r,v _ _ (av s ((s.ad _ _).trans f)) r⟩
   have Q:∀i,s.ab i=if i=w1 then true else false:=fun i=>by{rw[<-s.ac,c];by_cases h:i=w1<;>simp[h]}
   by_cases S:w1.1=0
   · rcases n with _|d
     · have K:∀x:Fin 1,x=w1:=fun x=>(eq_zero x).trans (eq_zero w1).symm
       refine mY (mX ⟨rfl,bb (y0 fun i=>by rw[Q,zM (K i)];rfl)
        (y0 fun i=>y0 fun j=>by rw[c,zM ⟨K i,K j⟩];rfl)
        fun _ _ _ _ o=>mG (by
         have:=(o 0).2;rw[c,zM ⟨K _,K _⟩] at this;cases this)⟩)
     · have z:w1=0:=mT S
       let σ:X _⦋d⦌:=s.ag d (aG 0) (cj 1 d) (fun _ _=>by rw[c,zM ⟨z.symm,z.symm⟩])
        (fun a=>⟨mx _,by
         rw[c,zN fun h=>by
          have:a.1+1=0:=(mR Fin.val h.2).trans S;omega]⟩)
       have J:s=cV σ:=bb (y0 fun i=>by
        rw[Q,z];dsimp[cV];by_cases h:i.1=0
        · rw[zM (mT h),zM h]
        · rw[zN fun f=>h (mR Fin.val f),zN h])
        (y0 fun i=>y0 fun j=>by
         rw[c,z];dsimp[cV];by_cases h:i.1=0∧j.1=0
         · rw[zM ⟨mT h.1,mT h.2⟩,zM h]
         · rw[zN fun f=>h ⟨mR Fin.val f.1,mR Fin.val f.2⟩,zN h])
        fun q y ψ l o=>by
         have W:∀a,1≤(ψ a).1:=fun a=>by{have E:y a=w1:=v _ _ (av s (l a a)) r;by_contra f;have a2:ψ a=w1:=mT (by omega);have:=(o a).2;rw[c,zM ⟨E,a2⟩] at this;cases this}
         let G:=jT ψ W
         have Y:(cj 1 d).comp (j7 G)=ψ:=ka (fun a=>mT (by
          have:=W a;change((ψ a).1-1)+1=(ψ a).1;omega))
         refine(g.2 q y ((aG 0).comp (j7 G)) ψ l (fun _ _=>by rw[c,zM ⟨z.symm,z.symm⟩]) o
          (fun a=>⟨mx _,by
           rw[c,zN fun h=>by
            have:=(mR Fin.val h.2).trans S;have:=W a;omega]⟩)).trans ?_
         have hn:=s.aj q d G (aG 0) (cj 1 d) (fun _ _=>by rw[c,zM ⟨z.symm,z.symm⟩])
          (fun a=>⟨mx _,by
           rw[c,zN fun h=>by
            have:a.1+1=0:=(mR Fin.val h.2).trans S;omega]⟩)
         refine zZ ?_ hn;congr 1;exact Y.symm
       exact mY (mY (mY (mX ⟨d,rfl,⟨σ,(cy σ).mp (J▸ak)⟩,J⟩)))
   · have e:w1.1=1:=by omega
     rcases n with _|(_|d)
     · omega
     · refine mY (mY (mX ⟨rfl,bb (y0 fun⟨O,ai⟩=>by
       change O<2 at ai;rw[Q];dsimp[fs];interval_cases O
       · rw[zN fun h=>by have:0=1:=(mR Fin.val h).trans e;omega];rfl
       · rw[zM (mT e.symm)];rfl)
       (y0 fun⟨O,ai⟩=>y0 fun⟨jv,bs⟩=>by
        change O<2 at ai;change jv<2 at bs;rw[c];dsimp[fs];interval_cases O<;>interval_cases jv <;>
         first
         | exact zM ⟨mT e.symm,mT e.symm⟩
         | exact zN fun h=>by first|exact Nat.zero_ne_one ((mR Fin.val h.1).trans e)|exact Nat.zero_ne_one ((mR Fin.val h.2).trans e))
       fun _ y ψ l o=>mG (by
        have E:y 0=w1:=v _ _ (av s (l 0 0)) r
        have F:ψ 0=w1:=mT (by
         have:(y 0).1≤(ψ 0).1:=(o 0).1;rw[E,e] at this;have:(ψ 0).1<2:=(ψ 0).2;omega)
        have:=(o 0).2;rw[c,zM ⟨E,F⟩] at this;cases this)⟩))
     · have b3:w1=⟨1,by omega⟩:=mT e
       let σ:X _⦋d⦌:=s.ag d (aG w1) (cj 2 d) (fun _ _=>by rw[c,zM ⟨rfl,rfl⟩])
        (fun a=>⟨by
         change w1.1≤a.1+2;omega,by
         rw[c,zN fun h=>by
          have:a.1+2=1:=(mR Fin.val h.2).trans e;omega]⟩)
       have J:s=cT σ:=bb (y0 fun i=>by
        rw[Q];change(if i=w1 then true else false)=if i.1=1 then true else false;by_cases h:i.1=1
        · rw[zM (mT (h.trans e.symm)),zM h]
        · rw[zN fun f=>h ((mR Fin.val f).trans e),zN h])
        (y0 fun i=>y0 fun j=>by
         rw[c];change(if i=w1∧j=w1 then true else false)=if i.1=1∧j.1=1 then true else false;by_cases h:i.1=1∧j.1=1
         · rw[zM ⟨mT (h.1.trans e.symm),mT (h.2.trans e.symm)⟩,zM h]
         · rw[zN fun f=>h ⟨(mR Fin.val f.1).trans e,(mR Fin.val f.2).trans e⟩,zN h])
        fun q y ψ l o=>by
         have R:∀a,2≤(ψ a).1:=fun a=>by
          have E:y a=w1:=v _ _ (av s (l a a)) r;have:1≤(ψ a).1:=by have N:(y a).1≤(ψ a).1:=(o a).1;rwa[E,e] at N
          by_contra f
          have bd:ψ a=w1:=mT (by omega);have:=(o a).2;rw[c,zM ⟨E,bd⟩] at this;cases this
         let G:=jU ψ R
         have Y:(cj 2 d).comp (j7 G)=ψ:=ka (fun a=>mT (by
          have:=R a;change((ψ a).1-2)+2=(ψ a).1;omega))
         refine(g.2 q y ((aG w1).comp (j7 G)) ψ l (fun _ _=>by rw[c,zM ⟨rfl,rfl⟩]) o
          (fun a=>⟨by
           change w1.1≤(ψ a).1;have:=R a;omega,by
           rw[c,zN fun h=>by
            have:(ψ a).1=1:=(mR Fin.val h.2).trans e;have:=R a;omega]⟩)).trans ?_
         have hn:=s.aj q d G (aG w1) (cj 2 d) (fun _ _=>by rw[c,zM ⟨rfl,rfl⟩])
          (fun a=>⟨by
           change w1.1≤a.1+2;omega,by
           rw[c,zN fun h=>by
            have:a.1+2=1:=(mR Fin.val h.2).trans e;omega]⟩)
         refine zZ ?_ hn;congr 1;exact Y.symm
       exact mY (mY (mY (mY ⟨d,rfl,⟨σ,(cx σ).mp (J▸ak)⟩,J⟩)))
 · have I:∀i,s.ab i=false:=fun i=>k9 fun h=>a1 ⟨i,h⟩
   have V:∀i j,s.aa i j=false:=fun i j=>k9 fun h=>l3 (kk (I i) (av s h));rcases n with _|m
   · exact mX ⟨rfl,bb (funext I) (y0 fun i=>y0 (V i)) fun _ _ _ l _=>mG (l3 (kk (V _ _) (l 0 0)))⟩
   · exact mG (P rfl 0 (dE s 0 ((I _).trans (I _).symm) (fun h=>by rw[I] at h;cases h)
      fun _ _ _ _ _ l _ _ _ _ _=>mG (by
       exact l3 (kk (V _ _) (l 0 0)))))
def jn(X:mP):Fin 3⊕(Bool×X.N)->(aC X:mP).N
 | Sum.inl ⟨0,_⟩=>
  N.mk
  (⟨ba X,⟨fun _ _ h _=>l3 h,fun _ _ _ _ h₁ _ _ _=>mG (l3 (h₁ 0 0))⟩⟩:
   (aC X:mP) _⦋0⦌)
  (by rw[SSet.nondegenerate_zero];trivial)
 | Sum.inl ⟨1,_⟩=>
  N.mk
  (⟨aF X,⟨fun _ _ _ _=>rfl,fun _ _ _ _ _ _ h₂ _=>mG (l3 (h₂ 0).2)⟩⟩:
   (aC X:mP) _⦋0⦌)
  (by rw[SSet.nondegenerate_zero];trivial)
 | Sum.inl ⟨_+2,_⟩=>
  N.mk
  (⟨fs X,⟨fun⟨iv,hi⟩ ⟨jv,hj⟩ h1 h2=>by
   change iv<2 at hi;change jv<2 at hj;dsimp[fs] at h1 h2 ⊢;interval_cases iv<;>interval_cases jv<;>first|rfl|exact mG (ly h1)|exact mG (ly h2),fun _ φ₁ _ ψ h₁ _ h₂ _=>mG (by
    have i:(φ₁ 0).1=1:=by{have:=h₁ 0 0;dsimp[fs] at this;split_ifs at this with h;exact h.1}
    have k:(φ₁ 0).1≤(ψ 0).1:=(h₂ 0).1;have l:(ψ 0).1<2:=(ψ 0).2;have b:=(h₂ 0).2;dsimp[fs] at b;rw[zM ⟨i,by omega⟩] at b;cases b)⟩⟩:
   (aC X:mP) _⦋1⦌)
  ((kw _ _).mpr
   ((kn _ _).mpr fun e=>by
    rw[mem_degenerate_iff] at e;obtain⟨m,n,a,_,j,c⟩:=e;have g:m=0:=by omega
    subst g;have d:=mR (fun s=>s.ab 0) c;have h1:=mR (fun s=>s.ab 1) c;dsimp[aq,fs] at d h1;have f:j7 a 0=j7 a 1:=mT (by have:(j7 a 0).1<1:=(j7 a 0).2;have:(j7 a 1).1<1:=(j7 a 1).2;omega)
    exact l3 (kk d ((mR j.ab f).trans h1))))
 | Sum.inr (false,x)=>
  N.mk
  (⟨cV x.simplex,jg x.simplex⟩:
   (aC X:mP) _⦋x.dim+1⦌)
  ((kw _ _).mpr
   ((cy x.simplex).mpr x.nonDegenerate))
 | Sum.inr (true,x)=>
  N.mk
  (⟨cT x.simplex,je x.simplex⟩:
   (aC X:mP) _⦋x.dim+2⦌)
  ((kw _ _).mpr
   ((cx x.simplex).mpr x.nonDegenerate))
instance fp (X:mP)[X.Finite]:(aC X:mP).Finite:=⟨Finite.of_surjective (jn (X:=X)) fun y=>by
  obtain⟨n,⟨y',h0⟩,rfl⟩:=y.mk_surjective;have d:=((aC X).mem_nonDegenerate_iff y').mp h0
  have c:∀{m}(b:n=m){a:(aC X:mP) _⦋m⦌}{ha},b▸y'.1=a.1->N.mk a ha=N.mk y' h0:=by{rintro _ rfl a _ h;obtain rfl:=mw h;rfl}
  rcases c8 y'.1 y'.2 d with
   ⟨b,h⟩|⟨b,h⟩|⟨b,h⟩|⟨_,b,σ,h⟩|⟨_,b,σ,h⟩
  exacts[⟨.inl 0,c b h⟩,⟨.inl 1,c b h⟩,⟨.inl 2,c b h⟩,⟨.inr (false,N.mk σ.1 σ.2),c b h⟩,⟨.inr (true,N.mk σ.1 σ.2),c b h⟩]⟩
def gK{d:ℕ}(r x:Fin (d+2))(h:x≠r):Fin (d+1):=if g:x<r then ⟨x.1,by omega⟩
 else ⟨x.1-1,by have:=l6 h;omega⟩
lemma bW{d:ℕ}{r x:Fin (d+2)}{h:x≠r}: r.succAbove (gK r x h)=x:=by
 dsimp[gK];split_ifs with g
 · exact kF r _ g
 · have:r.1<x.1:=mh (zJ g) (l6 h.symm);let j:Fin (d+1):=⟨x.1-1,by omega⟩;exact(kG r j (mc (show r.1≤x.1-1 by omega))).trans (mT (show x.1-1+1=x.1 by omega))
def bR{d m:ℕ}(r:Fin (d+2))(φ:Fin (m+1) →o Fin (d+2))(h:∀a,φ a≠r):Fin (m+1) →o Fin (d+1):=⟨fun a=>gK r (φ a) (h a),fun a b c=>(kS r).le_iff_le.mp
  (by rw[bW,bW];exact φ.monotone c)⟩
lemma a8{d m:ℕ}(r:Fin (d+2))(φ:Fin (m+1) →o Fin (d+2))(h:∀a,φ a≠r)(a:Fin (m+1)):r.succAbove (bR r φ h a)=φ a:=@bW d r (φ a) (h a)
lemma eG(X:mP)[X.KanComplex]:(aq X).Quasicategory:=by
 refine Quasicategory.mk fun n k d3 h0 hn=>?_
 have jv:0<k.1:=h0;have jA:k.1<n+2:=hn;let C:=aq X;let w:∀r:Fin (n+3),r≠k->au X (n+1):=fun r f=>lR (mV k r f≫d3)
 have ep:∀{xZ w3}(l:xZ≠k)(h₂:w3≠k){m}(dn dp:⦋m⦌⟶⦋n+1⦌),(∀a,xZ.succAbove (j7 dn a)=w3.succAbove (j7 dp a))->C.map dn.op (w xZ l)=C.map dp.op (w w3 h₂):=by
  intro xZ w3 l h₂ m dn dp iv;have hw:zG dn≫mV k xZ l=zG dp≫mV k w3 h₂:=by
   apply(cancel_mono Λ[n+2,k].ι).mp
   simp only[z1,horn.ι_ι];change zG (dn≫lF xZ)=zG (dp≫lF w3);exact mR zG (kb (iv))
  have hy:∀{q}(γ:⦋m⦌⟶⦋q⦌) (g:(Δ[q]:mP)⟶C),lR (zG γ≫g)=C.map γ.op (lR g):=fun γ g=>(k5 _ g).trans (kL (g.naturality γ.op) (mj (𝟙 _)));have:=mR (fun g=>lR (g≫d3)) hw;simpa only[z1,hy] using this
 have f3:∀{d}(s:au X d){a b c:Fin (d+1)},a≤b->b≤c->s.ab b=true->s.aa a c=(s.aa a b&&s.aa b c):=fun{d} s {a b c} ck xI _=>by
  cases E:s.aa a b<;>cases F:s.aa b c
  · exact k9 fun h=>by simp[s.af a b c ck xI h] at E
  · exact k9 fun h=>by simp[s.af a b c ck xI h] at E
  · exact k9 fun h=>by simp[s.ae b a c (s.ad a b▸E) h] at F
  · exact s.ae a b c E F
 have T:(0:Fin (n+3))≠k:=l7 (by omega);have gQ:last (n+2)≠k:=l7 (by omega);let dm:Fin (n+3)->{r:Fin (n+3) // r≠k}:=fun x=>if x=0 then ⟨last (n+2),gQ⟩ else ⟨0,T⟩
 have hf:∀x,x≠(dm x).1:=fun x=>by
  dsimp[dm];split_ifs with g
  · exact l7 (by rw[g];change 0≠n+2;omega)
  · exact g
 let ak:Fin (n+3)->Bool:=fun x=>(w (dm x).1 (dm x).2).ab (gK _ x (hf x));have c0:∀r (f:r≠k) a,(w r f).ab a=ak (r.succAbove a):=fun r f a=>mR (fun s=>s.ab 0) (ep f (dm (r.succAbove a)).2 (k7 ⦋0⦌ ⦋n+1⦌ a) (k7 ⦋0⦌ ⦋n+1⦌ (gK _ (r.succAbove a) (hf (r.succAbove a)))) fun _=>by dsimp[SimplexCategory.const];exact bW.symm)
 let bs:∀{r}(f:r≠k) (x y:Fin (n+3)),x≤y->x≠r->y≠r->Bool:=fun{r} f x y _ hx hy=>(w r f).aa (gK r x hx) (gK r y hy)
 have f2:∀{xZ w3}(l:xZ≠k)(h₂:w3≠k) x y (fw:x≤y) dR d2 d1 hy₂,bs l x y fw dR d2=bs h₂ x y fw d1 hy₂:=by
  intro xZ w3 l h₂ x y fw dR d2 d1 hy₂;let f1:Fin 2 →o Fin (n+3):=⟨fun i=>if i=0 then x else y,fun i j yR=>by fin_cases i<;>fin_cases j<;>simp_all⟩;have c3:∀r,x≠r->y≠r->∀i,f1 i≠r:=fun r hx hy i=>by fin_cases i<;>assumption
  exact mR (fun s=>s.aa 0 1) (ep l h₂ (k3 (bR xZ f1 (c3 xZ dR d2))) (k3 (bR w3 f1 (c3 w3 d1 hy₂))) fun i=>(@bW _ xZ (f1 i) (c3 xZ dR d2 i)).trans (@bW _ w3 (f1 i) (c3 w3 d1 hy₂ i)).symm)
 let ar:Fin (n+2)->Bool:=fun t=>if h:t.1=0 then bs gQ t.castSucc t.succ t.castSucc_lt_succ.le (l7 (by change t.1≠n+2;omega))
  (l7 (by change t.1+1≠n+2;omega))
  else bs T t.castSucc t.succ t.castSucc_lt_succ.le
   (l7 (by change t.1≠0;omega))
   (l7 (by change t.1+1≠0;omega))
 have es:∀r (f:r≠k) (t:Fin (n+2)) E F,bs f t.castSucc t.succ t.castSucc_lt_succ.le E F=ar t:=fun r f t E F=>by{dsimp only[ar];split_ifs<;>exact f2 f _ t.castSucc t.succ t.castSucc_lt_succ.le E F _ _}
 have dy:∀t:Fin (n+2),ar t=true->ak t.castSucc=true∧ak t.succ=true:=fun t ht=>by
  dsimp only[ar] at ht;split_ifs at ht with g
  all_goals
   have E:=av _ ht;have F:=av _ (((w _ _).ad _ _).trans ht);rw[c0,bW] at E F;exact⟨E,F⟩
 let df (i j:Fin (n+3)):Prop:=ak (min i j)=true∧∀t:Fin (n+2),min i.1 j.1≤t.1->t.1<max i.1 j.1->ar t=true;let D (i j:Fin (n+3)):Bool:=@decide (df i j) (zX _);have dl:∀i j,D i j=true↔df i j:=fun i j=>@decide_eq_true_iff (df i j) (zX _)
 have L:∀{i j:Fin (n+3)},i≤j->(D i j=true↔ak i=true∧∀t:Fin (n+2),i.1≤t.1->t.1<j.1->ar t=true):=fun{i j} yR=>by{have gL:i.1≤j.1:=yR;rw[dl];dsimp only[df];rw[min_eq_left yR,Nat.min_eq_left gL,Nat.max_eq_right gL]}
 have cB:∀i,D i i=ak i:=fun i=>by
  cases h:ak i
  · exact k9 fun c=>by have:=((L z9).mp c).1;simp[h] at this
  · exact(L z9).mpr ⟨h,fun _ a b=>mW b (not_lt.mpr a)⟩
 have eu:∀{i j:Fin (n+3)},i≤j->D i j=true->ak j=true:=fun{i j} yR h=>by
  obtain⟨Y,ha⟩:=(L yR).mp h;by_cases he:i.1=j.1
  · exact(mT he:i=j)▸Y
  · have gR:i.1<j.1:=mh (Fin.le_def.mp yR) he;let t:Fin (n+2):=⟨j.1-1,by omega⟩;exact(mT (show t.succ.1=j.1 by change j.1-1+1=j.1;omega):t.succ=j)▸(dy t (ha t (show i.1≤j.1-1 by omega) (show j.1-1<j.1 by omega))).2
 have R:∀i j,D i j=D j i:=fun i j=>by
  cases K:D i j<;>cases Q:D j i<;>try rfl
  · exfalso;have h:=(dl j i).mp Q;dsimp only[df] at h;rw[min_comm j i,min_comm j.1 i.1,max_comm j.1 i.1] at h;exact l3 (kk K ((dl i j).mpr h))
  · exfalso;have h:=(dl i j).mp K;dsimp only[df] at h;rw[min_comm i j,min_comm i.1 j.1,max_comm i.1 j.1] at h;exact l3 (kk Q ((dl j i).mpr h))
 have cn:∀i j q,i≤j->j≤q->D i q=true->D i j=true:=fun i j q yR cA h=>by{obtain⟨Y,ha⟩:=(L (yR.trans cA)).mp h;exact(L yR).mpr ⟨Y,fun t E F=>ha t E (lt_of_lt_of_le F cA)⟩}
 have N:∀i j q,D i j=true->D j q=true->D i q=true:=fun i j q E F=>by
  have hp:∀{a b c},a≤b->b≤c->D a b=true->D b c=true->D a c=true:=fun{a b c} ck xI K Q=>(L (ck.trans xI)).mpr ⟨((L ck).mp K).1,fun t iB iH=>if g:t.1<b.1 then ((L ck).mp K).2 t iB g else ((L xI).mp Q).2 t (by omega) iH⟩
  rcases zL i q with e0|hqi
  · rcases zL j i with dx|yR
    · exact(L e0).mpr ⟨eu dx ((R j i).trans E),fun t a b=>((L (zH dx e0)).mp F).2 t (zH (Fin.le_def.mp dx) a) b⟩
    · rcases zL j q with cA|hqj
      · exact hp yR cA E F
      · exact cn i q j e0 hqj E
  · rw[R];rcases zL j q with cA|hqj
    · exact(L hqi).mpr ⟨eu cA F,fun t a b=>((L (zH cA hqi)).mp ((R j i).trans E)).2 t (zH (Fin.le_def.mp cA) a) b⟩
    · rcases zL j i with dx|yR
      · exact hp hqj dx ((R q j).trans F) (R i j▸E)
      · exact cn q i j hqi yR ((R q j).trans F)
 have a0:∀r (f:r≠k) a b,(w r f).aa a b=D (r.succAbove a) (r.succAbove b):=by
  suffices ∀d r (f:r≠k) (a b:Fin (n+2)),a≤b->b.1-a.1=d->(w r f).aa a b=D (r.succAbove a) (r.succAbove b) by
   intro r f a b;rcases zL a b with h|h
   · exact this _ r f a b h rfl
   · rw[(w r f).ad,R];exact this _ r f b a h rfl
  intro d;induction d using Nat.strongRecOn with|_ d ih=>
  rcases d with _|d
  · intro r f a b ck hd;obtain rfl:a=b:=mT (by have:a.1≤b.1:=ck;omega);rw[(w r f).ac,c0,cB]
  ·
   intro r f a b ck hd;have hE:a.1+1<n+2:=by have:=b.2;omega
   let a1:Fin (n+2):=⟨a.1+1,hE⟩;rcases d with _|d
   · obtain rfl:b=a1:=mT (show b.1=a.1+1 by omega);have gR:(r.succAbove a).1<(r.succAbove a1).1:=kS r (show a<a1 by change a.1<a.1+1;omega);let u:=r.succAbove a;let v:=r.succAbove a1;have bL:u≤v:=mS gR;have eI:u≠r:=l4 r a;have eP:v≠r:=l4 r a1;have hQ:v.1=u.1+1∨(r.1=u.1+1∧v.1=u.1+2):=by
      dsimp only[u,v];have:=r.2;by_cases K:a.castSucc<r<;>by_cases Q:a1.castSucc<r
      · rw[kF r a K,kF r a1 Q];exact mX rfl
      · rw[kF r a K,kG r a1 (zJ Q)];exact mY ⟨by change r.1=a.1+1;have:a.1<r.1:=K;have:¬a.1+1<r.1:=Q;omega,rfl⟩
      · exact mW (lt_of_lt_of_le (show a.1<a.1+1 by omega) (mS Q)) (not_lt.mpr (zJ K))
      · rw[kG r a (zJ K),kG r a1 (zJ Q)];exact mX rfl
     have hT:gK r u eI=a:=kE (bW);have hU:gK r v eP=a1:=kE (bW);rcases hQ with hg1|⟨hgr,hg2⟩
     · let t:Fin (n+2):=⟨u.1,by omega⟩;have ho:t.castSucc=u:=rfl;have hq:t.succ=v:=mT hg1.symm;have he:=es r f t (ho▸eI) (hq▸eP);dsimp only[bs] at he;have h4:(w r f).aa a a1=ar t:=by
        convert he using 2
        · exact(kE (bW.trans ho)).symm
        · exact(kE (bW.trans hq)).symm
       rw[h4];cases ha:ar t<;>symm
       · rw[Bool.eq_false_iff];intro H;exact l3 (kk ha (((L bL).mp H).2 t z9 (by omega)))
       · exact(L bL).mpr ⟨(dy t ha).1,fun t' E F=>by
         obtain rfl:t'=t:=mT (show t'.1=u.1 by omega);exact ha⟩
     · let s:Fin (n+3):=if u.1=0 then last (n+2) else 0
       have bd:s≠k:=by dsimp[s];split_ifs<;>assumption
       have e4:u.1=0->2<n+2:=fun iL=>by{have iy:r.1=1:=hgr.trans (by rw[iL]);have:k.1≠1:=fun c=>f (mT (iy.trans c.symm));omega}
       have dd:u≠s:=l7 (by
        dsimp[s];split_ifs with g;exacts[by have:=e4 g;change u.1≠n+2;omega,g])
       have hrs:r≠s:=l7 (by
        dsimp[s];split_ifs with g;exacts[by have:=e4 g;change r.1≠n+2;omega,by change r.1≠0;omega])
       have hvs:v≠s:=l7 (by
        dsimp[s];split_ifs with g;exacts[by have:=e4 g;change v.1≠n+2;omega,by change v.1≠0;omega])
       let t0:Fin (n+2):=⟨u.1,by omega⟩;let t1:Fin (n+2):=⟨u.1+1,by omega⟩;have h5:(w r f).aa a a1=bs bd u v bL dd hvs:=by{rw[<-hT,<-hU];exact f2 f bd u v bL eI eP dd hvs}
       rw[h5];dsimp only[bs];have hs:gK s u dd≤gK s r hrs:=(kS s).le_iff_le.mp (by rw[bW,bW];change u.1≤r.1;omega);have hm:gK s r hrs≤gK s v hvs:=(kS s).le_iff_le.mp (by rw[bW,bW];change r.1≤v.1;omega);have eS:t0.succ=r:=mT hgr.symm;have gi:t1.castSucc=r:=mT hgr.symm;have gj:t1.succ=v:=mT hg2.symm;have h6:(w s bd).aa (gK s u dd) (gK s r hrs)=ar t0:=by{have gd:t0.castSucc=u:=rfl;simpa only[bs,gd,eS] using es s bd t0 (gd▸dd) (eS▸hrs)}
       have ia:(w s bd).aa (gK s r hrs) (gK s v hvs)=ar t1:=by{simpa only[bs,gi,gj] using es s bd t1 (gi▸hrs) (gj▸hvs)}
       by_cases fk:ak r=true
       · rw[f3 (w s bd) hs hm ((c0 s bd _).trans ((mR ak bW).trans fk)),h6,ia];cases g0:ar t0<;>cases K:ar t1<;>symm
         · refine k9 fun H=>?_;exact l3 (kk g0 (((L bL).mp H).2 t0 z9 (by omega)))
         · refine k9 fun H=>?_;exact l3 (kk g0 (((L bL).mp H).2 t0 z9 (by omega)))
         · refine k9 fun H=>?_;exact l3 (kk K (((L bL).mp H).2 t1 (show u.1≤u.1+1 by omega) (show u.1+1<v.1 by omega)))
         · exact(L bL).mpr ⟨(dy t0 g0).1,fun t' E F=>by
           rcases show t'=t0∨t'=t1 by (rcases show t'.1=u.1∨t'.1=u.1+1 by omega with h|h<;>[left;right]<;>exact mT h) with rfl|rfl<;>assumption⟩
       · have c3:(w s bd).aa (gK s u dd) (gK s v hvs)=false:=k9 fun H=>fk (by
          have:=av _ ((w s bd).ad _ _▸(w s bd).af _ _ _ hs hm H);rwa[c0,bW] at this)
         rw[c3];symm;rw[Bool.eq_false_iff];intro H;exact fk (eS▸(dy t0 (((L bL).mp H).2 t0 z9 (by omega))).2)
   · have cd:a≤a1:=mc (mC a.1);have ek:a1≤b:=mc (show a.1+1≤b.1 by omega);have i1:=ih 1 (by omega) r f a a1 cd (by change a.1+1-a.1=1;omega);have i2:=ih (d+1) (by omega) r f a1 b ek (by change b.1- (a.1+1)=d+1;omega);have dr:=(kS r).monotone cd;have ea:=(kS r).monotone ek;by_cases fj:(w r f).ab a1=true
     · rw[f3 (w r f) cd ek fj,i1,i2];cases K:D (r.succAbove a) (r.succAbove a1)<;>cases Q:D (r.succAbove a1) (r.succAbove b)<;>symm
       · exact k9 fun c=>l3 (kk K (cn _ _ _ dr ea c))
       · exact k9 fun c=>l3 (kk K (cn _ _ _ dr ea c))
       · exact k9 fun c=>l3 (kk Q (N _ _ _ (R _ _▸cn _ _ _ dr ea c) c))
       · exact N _ _ _ K Q
     · refine(k9 fun c=>fj (av _
       ((w r f).ad _ _▸(w r f).af _ _ _ cd ek c))).trans ?_
       symm;exact k9 fun c=>fj ((c0 r f a1).trans (eu dr (cn _ _ _ dr ea c)))
 have hD:∃(ds:∀(m:ℕ) (φ ψ:Fin (m+1) →o Fin (n+3)),(∀a,D 0 (φ a)=true)->(∀a,D 0 (ψ a)=false)->X _⦋m⦌),(∀b3 cs (α:⦋b3⦌⟶⦋cs⦌) φ ψ l h₂,ds b3 (φ.comp α.toOrderHom) (ψ.comp α.toOrderHom) (fun a=>l (α.toOrderHom a)) (fun a=>h₂ (α.toOrderHom a))=X.map α.op (ds cs φ ψ l h₂))∧(∀r (f:r≠k) m (φ ψ:Fin (m+1) →o Fin (n+2)) l h₂ c1 c2,ds m ((j9 (lF r)) φ) ((j9 (lF r)) ψ) c1 c2=(w r f).ag m φ ψ l h₂):=by
  by_cases ed:ak 0=true
  · by_cases dq:∀j,D 0 j=true
    · exact⟨fun _ _ _ _ h₂=>l3 (kk (dq _) (h₂ 0)),fun _ _ _ _ _ _ h₂=>l3 (kk (dq _) (h₂ 0)),fun _ _ _ _ _ _ _ _ c2=>l3 (kk (dq _) (c2 0))⟩
    · obtain⟨p,hpn,yF⟩:∃p<n+2,∀j:Fin (n+3),D 0 j=true↔j.1≤p:=by
       let S:=lz fun j:Fin (n+3)=>D 0 j=false
       have hb:S.Nonempty:=by
        push Not at dq;obtain⟨j,hj⟩:=dq
        exact⟨j,la ⟨l9 _,k9 hj⟩⟩
       let j0:=S.min' hb;have e3:D 0 j0=false:=(lm (min'_mem S hb)).2;have jm:0<j0.1:=lB fun c=>by{rw[show j0=0 from mT c,cB,ed] at e3;cases e3}
       refine⟨j0.1-1,by have:=j0.2;omega,fun j=>⟨fun hj=>?_,fun hj=>?_⟩⟩
       · by_contra c;exact l3 (kk e3
         (cn 0 j0 j (mx _) (show j0.1≤j.1 by omega) hj))
       · by_contra c;have:j0≤j:=min'_le S j (la ⟨l9 _,k9 c⟩)
         have:j0.1≤j.1:=this;omega
      let q:=n+1-p;let Z:Fin (p+1) →o Fin (n+3):=⟨fun a=>⟨a.1,by omega⟩,fun _ _ h=>h⟩;let eR:Fin (q+1) →o Fin (n+3):=⟨fun b=>⟨p+1+b.1,by omega⟩,fun _ _ h=>Nat.add_le_add_left h _⟩;let P:mP:=Δ[p]⊗Δ[q];let cF:∀(d c:ℕ),(Δ[d]:mP).Subcomplex:=fun d c=>match d with
       | 0=>mO 0
       | d'+1=>if H:c<d'+2 then Λ[d'+1,⟨c,H⟩] else mO (d'+1)
      have f0:∀d c,0<d->c≤d->anodyneExtensions (cF d c).ι:=by
       rintro(_|d') c hd H; · omega
       dsimp[cF];rw[zO (by omega)];exact anodyneExtensions.horn_ι _
      have fP:∀d c {m} (u:(Δ[d]:mP) _⦋m⦌),(c≤d->0<d)->(u∈(cF d c).obj (op ⦋m⦌)↔∃i:Fin (d+1),i.1≠c∧∀a,(j7 (mN u)) a≠i):=by
       rintro(_|d') c m u hpos
       · have jd:0<c:=by omega
         dsimp[cF];rw[SSet.mem_boundary_iff_notMem_range];exact⟨fun⟨i,Y⟩=>⟨i,by omega,fun a e=>Y ⟨a,e⟩⟩,fun⟨i,_,Y⟩=>⟨i,fun⟨a,e⟩=>Y a e⟩⟩
       · dsimp[cF];split_ifs with H
         · rw[lE];refine⟨fun h=>?_,fun⟨i,hik,Y⟩ e=>?_⟩
           · by_contra g;push Not at g;apply h;ext i
             simp only[Set.mem_union,Set.mem_range,Set.mem_singleton_iff,Set.mem_univ,iff_true];exact if e:i.1=c then mY (mT e) else mX (g i e)
           · rcases(Set.mem_union _ _ _).mp (e.symm▸mr i) with⟨a,ha⟩|he
             · exact Y a ha
             · exact hik (mR Fin.val (kP he))
         · rw[SSet.mem_boundary_iff_notMem_range];exact⟨fun⟨i,Y⟩=>⟨i,by omega,fun a e=>Y ⟨a,e⟩⟩,fun⟨i,_,Y⟩=>⟨i,fun⟨a,e⟩=>Y a e⟩⟩
      let A:=cF p k.1;let B:=if k.1≤p then mO q else cF q (k.1- (p+1));let U:P.Subcomplex:=A.unionProd B;have hN:anodyneExtensions U.ι:=by
       by_cases hk:k.1≤p
       · exact anodyneExtensions_unionProd_ι' A B (f0 p k.1 (by omega) hk)
       · dsimp[U,B];rw[zN hk];exact anodyneExtensions_unionProd_ι A _ (f0 q _ (by omega) (by omega))
      have eD:∀{m}(z:P _⦋m⦌),z∈U.obj (op ⦋m⦌)↔∃r:Fin (n+3),r≠k∧(∀a,Z ((j7 (mN z.1)) a)≠r)∧(∀a,eR ((j7 (mN z.2)) a)≠r):=by
       intro m ⟨u,v⟩;have hF:=fP p k.1 u fun _=>by omega
       have hH:v∈B.obj (op ⦋m⦌)↔∃j:Fin (q+1),p+1+j.1≠k.1∧∀a,(j7 (mN v)) a≠j:=by
        dsimp[B];split_ifs with hk
        · rw[SSet.mem_boundary_iff_notMem_range];exact⟨fun⟨j,hj⟩=>⟨j,by omega,fun a e=>hj ⟨a,e⟩⟩,fun⟨j,_,hj⟩=>⟨j,fun⟨a,e⟩=>hj a e⟩⟩
        · refine(fP q _ v fun _=>by omega).trans ⟨fun⟨j,E,F⟩=>⟨j,by omega,F⟩,fun⟨j,E,F⟩=>⟨j,by omega,F⟩⟩
       show(u∈( ⊤ :(Δ[p]:mP).Subcomplex).obj _∧v∈B.obj _)∨(u∈A.obj _∧v∈( ⊤ :(Δ[q]:mP).Subcomplex).obj _)↔_;refine(or_congr (and_iff_right trivial) (and_iff_left trivial)).trans ?_
       rw[hF,hH];constructor
       · rintro(⟨j,yS,hj⟩|⟨i,hik,Y⟩)
         · exact⟨eR j,l7 yS,fun a=>l7 (by have:((j7 (mN u)) a).1<p+1:=((j7 (mN u)) a).2;change((j7 (mN u)) a).1≠p+1+j.1;omega),fun a c=>hj a (mT (Nat.add_left_cancel (show p+1+_=p+1+j.1 from mR Fin.val c)))⟩
         · exact⟨Z i,l7 hik,fun a c=>Y a (mT (mR (fun x:Fin (n+3)=>x.1) c)),fun a=>l7 (by have:=i.2;change p+1+_≠i.1;omega)⟩
       · rintro⟨r,hl,E,F⟩;by_cases iA:r.1≤p
         · exact mY ⟨⟨r.1,lN iA⟩,l6 hl,fun a c=>E a (mT (mR (fun x:Fin (p+1)=>x.1) c))⟩
         · exact mX ⟨⟨r.1- (p+1),by have:r.1<n+3:=r.2;change r.1- (p+1)<n+1-p+1;omega⟩,by have:=l6 hl;intro e;change p+1+(r.1- (p+1))=k.1 at e;omega,fun a c=>F a (mT (by have gE:=mR (fun x:Fin (q+1)=>x.1) c;change _=r.1- (p+1) at gE;change p+1+_=r.1;rw[gE];omega))⟩
      let ev:∀r (f:r≠k){m} (z:P _⦋m⦌),(∀a,Z ((j7 (mN z.1)) a)≠r)->(∀a,eR ((j7 (mN z.2)) a)≠r)->X _⦋m⦌:=fun r f {m} z E F=>let φ:=bR r (Z.comp (j7 (mN z.1))) E
       let ψ:=bR r (eR.comp (j7 (mN z.2))) F;have pL:∀a,((j7 (mN z.1)) a).1≤p:=fun a=>lO ((j7 (mN z.1)) a).2
       (w r f).ag m φ ψ
        (fun a b=>(a0 r f _ _).trans (by
         rw[a8 r _ E,a8 r _ E];exact N _ 0 _ (R 0 _▸(yF _).mpr (pL a)) ((yF _).mpr (pL b))))
        (fun a=>⟨(kS r).le_iff_le.mp (by
         rw[a8 r _ E,a8 r _ F];exact Nat.le_trans (pL a) (Nat.le_trans (mC p) (le_add_right _ _))),(a0 r f _ _).trans (by
          rw[a8 r _ E,a8 r _ F];refine k9 fun c=>?_;have:=(yF _).mp (N 0 _ _ ((yF _).mpr (pL a)) c);change p+1+_≤p at this;omega)⟩)
      have fR:∀{xZ w3}(ai:xZ≠k)(cp:w3≠k){m}(z:P _⦋m⦌) a1 b1 a2 b2,ev xZ ai z a1 b1=ev w3 cp z a2 b2:=by
       intro xZ w3 ai cp m z a1 b1 a2 b2;let S':=lz fun x:Fin (n+3)=>x≠xZ∧x≠w3;let q':=S'.card-1;have i0:0<S'.card:=Finset.card_pos.mpr ⟨Z ((j7 (mN z.1)) 0),la ⟨l9 _,a1 0,a2 0⟩⟩;let W:=S'.orderIsoOfFin (show S'.card=q'+1 by omega);have V:∀i,(W i).1≠xZ:=fun i=>(lm (W i).2).2.1;have b0:∀i,(W i).1≠w3:=fun i=>(lm (W i).2).2.2;let I:Fin (q'+1) →o Fin (n+3):=⟨fun i=>(W i).1,fun _ _ h=>W.monotone h⟩;have H:=ep ai cp (k3 (bR xZ I V)) (k3 (bR w3 I b0)) fun i=>(@bW _ xZ (I i) (V i)).trans (@bW _ w3 (I i) (b0 i)).symm;let G:Fin (m+1) →o Fin (q'+1):=⟨fun a=>W.symm ⟨_,la ⟨l9 _,a1 a,a2 a⟩⟩,fun _ _ h=>W.symm.monotone (Z.monotone ((j8 (mN z.1)) h))⟩;let J:Fin (m+1) →o Fin (q'+1):=⟨fun a=>W.symm ⟨_,la ⟨l9 _,b1 a,b2 a⟩⟩,fun _ _ h=>W.symm.monotone (eR.monotone ((j8 (mN z.2)) h))⟩
       have eT:(bR xZ I V).comp G=bR xZ (Z.comp (j7 (mN z.1))) a1:=ka (fun a=>kE (by
        exact(a8 xZ I V _).trans ((mR z6 (W.apply_symm_apply _)).trans (a8 xZ (Z.comp (j7 (mN z.1))) a1 a).symm)))
       have gl:(bR xZ I V).comp J=bR xZ (eR.comp (j7 (mN z.2))) b1:=ka (fun a=>kE (by
        exact(a8 xZ I V _).trans ((mR z6 (W.apply_symm_apply _)).trans (a8 xZ (eR.comp (j7 (mN z.2))) b1 a).symm)))
       have hV:(bR w3 I b0).comp G=bR w3 (Z.comp (j7 (mN z.1))) a2:=ka (fun a=>kE (by
        exact(a8 w3 I b0 _).trans ((mR z6 (W.apply_symm_apply _)).trans (a8 w3 (Z.comp (j7 (mN z.1))) a2 a).symm)))
       have hX:(bR w3 I b0).comp J=bR w3 (eR.comp (j7 (mN z.2))) b2:=ka (fun a=>kE (by
        exact(a8 w3 I b0 _).trans ((mR z6 (W.apply_symm_apply _)).trans (a8 w3 (eR.comp (j7 (mN z.2))) b2 a).symm)))
       have eg:∀a b,(C.map (k3 (bR xZ I V)).op (w xZ ai)).aa (G a) (G b)=true:=fun a b=>by change(w xZ ai).aa ((bR xZ I V).comp G a) ((bR xZ I V).comp G b)=true;rw[eT];exact(a0 xZ ai _ _).trans (by rw[a8 xZ _ a1,a8 xZ _ a1];exact N _ 0 _ (R 0 _▸(yF _).mpr (lO ((j7 (mN z.1)) _).2)) ((yF _).mpr (lO ((j7 (mN z.1)) _).2)))
       have dt:∀a,G a≤J a∧(C.map (k3 (bR xZ I V)).op (w xZ ai)).aa (G a) (J a)=false:=fun a=>⟨W.symm.monotone (mc (Nat.le_trans (lO ((j7 (mN z.1)) a).2) (Nat.le_trans (mC p) (le_add_right _ _)))),by change(w xZ ai).aa ((bR xZ I V).comp G a) ((bR xZ I V).comp J a)=false;rw[eT,gl];exact(a0 xZ ai _ _).trans (by rw[a8 xZ _ a1,a8 xZ _ b1];exact k9 fun c=>by have:=(yF _).mp (N 0 _ _ ((yF _).mpr (lO ((j7 (mN z.1)) _).2)) c);change p+1+_≤p at this;omega)⟩
       have hL:(C.map (k3 (bR xZ I V)).op (w xZ ai)).ag m G J eg dt=ev xZ ai z a1 b1:=by{change(w xZ ai).ag m ((bR xZ I V).comp G) ((bR xZ I V).comp J) _ _=ev xZ ai z a1 b1;exact(show ∀ u1 v1 u2 v2 p1 q1 p2 q2,u1=u2->v1=v2->(w xZ ai).ag m u1 v1 p1 q1=(w xZ ai).ag m u2 v2 p2 q2 by rintro _ _ _ _ _ _ _ _ rfl rfl;rfl) _ _ _ _ _ _ _ _ eT gl}
       have hR:(C.map (k3 (bR w3 I b0)).op (w w3 cp)).ag m G J (fun a b=>H▸eg a b) (fun a=>⟨(dt a).1,H▸(dt a).2⟩)=ev w3 cp z a2 b2:=by{change(w w3 cp).ag m ((bR w3 I b0).comp G) ((bR w3 I b0).comp J) _ _=ev w3 cp z a2 b2;exact(show ∀ u1 v1 u2 v2 p1 q1 p2 q2,u1=u2->v1=v2->(w w3 cp).ag m u1 v1 p1 q1=(w w3 cp).ag m u2 v2 p2 q2 by rintro _ _ _ _ _ _ _ _ rfl rfl;rfl) _ _ _ _ _ _ _ _ hV hX}
       exact kk hL (((show ∀(u v:au X _) a b c d,u=v->u.ag m G J a b=v.ag m G J c d by rintro _ _ _ _ _ _ rfl;rfl) _ _ _ _ _ _ H).trans hR)
      let wD:(U:mP)⟶X:=
       {app:=fun⟨m⟩=>ml fun z=>by
         induction m using lr with|_ d=>
         have hz:=(eD z.1).mp z.2;exact ev _ (k8 hz).1 z.1 (k8 hz).2.1 (k8 hz).2.2
        naturality:=fun⟨b3⟩ ⟨cs⟩ θ=>kQ _ _ fun z=>by
         induction b3 using lr with|_ hM=>
         induction cs using lr with|_ gb=>
         have hz:=(eD z.1).mp z.2;obtain⟨f,E,F⟩:=k8 hz;let r:=lZ hz;change ev _ _ (P.map θ z.1) _ _=X.map θ (ev r f z.1 E F);refine(fR _ f (P.map θ z.1) _ _ (fun a=>E (θ.unop.toOrderHom a)) (fun a=>F (θ.unop.toOrderHom a))).trans ?_
         refine(?_:_=(w r f).ag gb ((bR r (Z.comp (j7 (mN z.1.1))) E).comp θ.unop.toOrderHom) ((bR r (eR.comp (j7 (mN z.1.2))) F).comp θ.unop.toOrderHom) _ _).trans ((w r f).aj gb hM θ.unop _ _ _ _)
         congr 1}
      have:Fibration (terminal.from X):=by{rw[<-isFibrant_iff];infer_instance}
      have:zB U.ι (terminal.from X):=hN _ ((fibration_iff _).mp ‹ _ › );have sq:CommSq wD U.ι (terminal.from X) (terminal.from P):=⟨lW _ _⟩;let g:P⟶X:=sq.lift;have hg:U.ι≫g=wD:=sq.fac_left;let fL:∀{m} (φ ψ:Fin (m+1) →o Fin (n+3)),(∀a,D 0 (φ a)=true)->(∀a,D 0 (ψ a)=false)->P _⦋m⦌:=fun{m} φ ψ l h₂=>let ix:∀a,p<(ψ a).1:=fun a=>Nat.lt_of_not_ge fun c=>l3 (kk ((yF _).mpr c) (h₂ a));(mj (k3 ⟨fun a=>⟨(φ a).1,lN ((yF _).mp (l a))⟩,fun _ _ h=>φ.monotone h⟩),mj (k3 ⟨fun a=>⟨(ψ a).1- (p+1),by have:=ix a;have:(ψ a).1<n+3:=(ψ a).2;dsimp[q];omega⟩,fun _ _ h=>lg (ψ.monotone h) _⟩));refine⟨fun m φ ψ l h₂=>g.app _ (fL φ ψ l h₂),fun b3 cs α φ ψ l h₂=>kL (g.naturality α.op) (fL φ ψ l h₂),fun r f m φ ψ l h₂ c1 c2=>?_⟩
      let z:=fL ((j9 (lF r)) φ) ((j9 (lF r)) ψ) c1 c2;have hu:∀a,Z ((j7 (mN z.1)) a)=r.succAbove (φ a):=fun a=>mT (by change((j7 (mN (mj _))) a).1=_;rw[k4];rfl)
      have hv:∀a,eR ((j7 (mN z.2)) a)=r.succAbove (ψ a):=fun a=>mT (by have:p<(r.succAbove (ψ a)).1:=Nat.lt_of_not_ge fun c=>l3 (kk ((yF _).mpr c) (c2 a));change p+1+((j7 (mN z.2)) a).1=_;change p+1+((j7 (mN (mj _))) a).1=_;rw[k4];change p+1+((r.succAbove (ψ a)).1- (p+1))=_;omega)
      have cd:∀a,Z ((j7 (mN z.1)) a)≠r:=fun a=>(hu a).symm▸l4 r (φ a);have el:∀a,eR ((j7 (mN z.2)) a)≠r:=fun a=>(hv a).symm▸l4 r (ψ a);have iR:z∈U.obj (op ⦋m⦌):=(eD z).mpr ⟨r,f,cd,el⟩;refine((kd hg (op ⦋m⦌)) ⟨z,iR⟩).trans ?_
      refine(fR _ f z _ _ cd el).trans ?_
      dsimp only[ev];have e1:bR r (Z.comp (j7 (mN z.1))) cd=φ:=ka (fun a=>kE ((a8 r _ cd a).trans (hu a)));have e2:bR r (eR.comp (j7 (mN z.2))) el=ψ:=ka (fun a=>kE ((a8 r _ el a).trans (hv a)));generalize_proofs u1 u2;revert u1 u2;rw[e1,e2];intros;rfl
  · exact⟨fun _ _ _ l _=>mW (cB 0▸N 0 _ 0 (l 0) (R 0 _▸l 0)) ed,fun _ _ _ _ _ l _=>mW (cB 0▸N 0 _ 0 (l 0) (R 0 _▸l 0)) ed,fun _ _ _ _ _ _ _ c1 _=>mW (cB 0▸N 0 _ 0 (c1 0) (R 0 _▸c1 0)) ed⟩
 obtain⟨ds,hA,hB⟩:=hD;have eb:∀{m} (φ:Fin (m+1) →o Fin (n+3)),(∀a b,D (φ a) (φ b)=true)->¬D 0 (φ 0)=true->∀a,φ a≠0:=fun φ l h0 a c=>h0 (c▸l a 0);have eF:∀{m} (φ ψ:Fin (m+1) →o Fin (n+3)),(∀a b,D (φ a) (φ b)=true)->(∀a,φ a≤ψ a∧D (φ a) (ψ a)=false)->¬D 0 (φ 0)=true->∀a,ψ a≠0:=fun φ ψ l h₂ h0 a c=>eb φ l h0 a (mD (c▸(h₂ a).1) (mx _));let τ:au X (n+2):=
  {ab:=ak,aa:=D,ac:=cB,ad:=R,ae:=N,af:=cn,ag:=fun m φ ψ l h₂=>if O:D 0 (φ 0)=true then
    ds m φ ψ (fun a=>N 0 _ _ O (l 0 a))
     (fun a=>k9 fun c=>l3
      ((h₂ a).2.symm.trans (N _ 0 _ (R 0 _▸N 0 _ _ O (l 0 a)) c)))
    else (w 0 T).ag m (bR 0 φ (eb φ l O)) (bR 0 ψ (eF φ ψ l h₂ O))
     (fun a b=>(a0 0 T _ _).trans (by rw[a8,a8];exact l a b))
     (fun a=>⟨(kS 0).le_iff_le.mp (by rw[a8,a8];exact(h₂ a).1),(a0 0 T _ _).trans (by rw[a8,a8];exact(h₂ a).2)⟩)
   aj:=fun b3 cs α φ ψ l h₂=>by
    by_cases O:D 0 (φ 0)=true
    · have h':D 0 ((φ.comp α.toOrderHom) 0)=true:=N 0 _ _ O (l 0 _)
      rw[zO h',zO O];exact hA b3 cs α φ ψ (fun a=>N 0 _ _ O (l 0 a)) (fun a=>k9 fun c=>l3 ((h₂ a).2.symm.trans (N _ 0 _ (R 0 _▸N 0 _ _ O (l 0 a)) c)))
    · have h':¬D 0 ((φ.comp α.toOrderHom) 0)=true:=fun c=>O (N 0 _ _ c (l _ 0))
      rw[zP h',zP O];refine(?_:_=(w 0 T).ag b3 ((bR 0 φ (eb φ l O)).comp α.toOrderHom) ((bR 0 ψ (eF φ ψ l h₂ O)).comp α.toOrderHom) _ _).trans ((w 0 T).aj b3 cs α _ _ _ _)
      congr 1}
 refine⟨k6 τ,(horn.hom_ext _ _ fun r f=>?_).symm⟩
 have hL:(Λ[n+2,k].ι≫(lR (X:=C)).symm τ).app _ (horn.face k r f)=C.map (lF r).op τ:=by
  refine(k5 (mV k r f) _).symm.trans ?_
  rw[<-z1,horn.ι_ι];exact(bl r (k6 τ)).trans (mR (C.δ r) (k4 _ τ))
 rw[hL,show d3.app _ (horn.face k r f)=w r f from (k5 (mV k r f) d3).symm];refine bb (y0 fun a=>(c0 r f a).symm) (y0 fun a=>y0 fun b=>(a0 r f a b).symm) fun m φ ψ l h₂=>?_
 by_cases O:D 0 (r.succAbove (φ 0))=true
 · change(if h:D 0 (r.succAbove (φ 0))=true then _ else _)=_;rw[zO O];exact hB r f m φ ψ (fun a b=>(a0 r f _ _).trans (l a b)) (fun a=>⟨(h₂ a).1,(a0 r f _ _).trans (h₂ a).2⟩) _ _
 · change(if h:D 0 (r.succAbove (φ 0))=true then _ else _)=_;rw[zP O];by_cases fe:r=0
   · subst fe;exact(show ∀ u1 v1 u2 v2 p1 q1 p2 q2,u1=u2->v1=v2->(w 0 T).ag m u1 v1 p1 q1=(w 0 T).ag m u2 v2 p2 q2 by rintro _ _ _ _ _ _ _ _ rfl rfl;rfl) _ _ _ _ _ _ _ _ (ka (fun a=>l8 (a8 0 _ _ a))) (ka (fun a=>l8 (a8 0 _ _ a)))
   · have gB:∀a,φ a≠0:=fun a c=>O (by
      have hS:r.succAbove (φ a)=0:=c▸kF r 0 (lB (l6 fe));exact N 0 _ _ (hS▸(cB _).trans (av τ (l a 0))) (l a 0))
     have h3:∀a,ψ a≠0:=fun a c=>gB a (mD (c▸(h₂ a).1) (mx _));let M:Fin (n+2):=gK 0 r fe;have H:=ep T f (lF M) (lF 0) fun u=>by{change(M.succAbove u).succ=r.succAbove u.succ;have:r=M.succ:=(@bW _ 0 r (by assumption)).symm;rw[this,Fin.succ_succAbove_succ]}
     let G:=bR 0 φ gB;let J:=bR 0 ψ h3;have eU:(j9 (lF M)) G=bR 0 ((j9 (lF r)) φ) (eb ((j9 (lF r)) φ) l O):=ka (fun a=>l8 ((show(M.succAbove (G a)).succ=r.succAbove (φ a) from kk (Fin.succ_succAbove_succ M (G a)) ((mR M.succ.succAbove (a8 0 φ gB a)).trans (mR ( ·.succAbove (φ a)) (@bW _ 0 r (by assumption))))).trans (a8 0 ((j9 (lF r)) φ) _ a).symm));have gA:(j9 (lF M)) J=bR 0 ((j9 (lF r)) ψ) (eF ((j9 (lF r)) φ) ((j9 (lF r)) ψ) l (fun a=>⟨(kS r).monotone (h₂ a).1,(h₂ a).2⟩) O):=ka (fun a=>l8 ((show(M.succAbove (J a)).succ=r.succAbove (ψ a) from kk (Fin.succ_succAbove_succ M (J a)) ((mR M.succ.succAbove (a8 0 ψ h3 a)).trans (mR ( ·.succAbove (ψ a)) (@bW _ 0 r (by assumption))))).trans (a8 0 ((j9 (lF r)) ψ) _ a).symm));have hY:(j9 (lF 0)) G=φ:=ka (fun a=>@bW _ 0 (φ a) (by apply_assumption));have hZ:(j9 (lF 0)) J=ψ:=ka (fun a=>@bW _ 0 (ψ a) (by apply_assumption));have k1:∀a b,(C.map (lF M).op (w 0 T)).aa (G a) (G b)=true:=fun a b=>by change(w 0 T).aa ((j9 (lF M)) G a) ((j9 (lF M)) G b)=true;rw[eU];exact(a0 0 T _ _).trans (by rw[a8,a8];exact l a b)
     have k2:∀a,G a≤J a∧(C.map (lF M).op (w 0 T)).aa (G a) (J a)=false:=fun a=>⟨(kS 0).le_iff_le.mp (by rw[a8,a8];exact(h₂ a).1),by change(w 0 T).aa ((j9 (lF M)) G a) ((j9 (lF M)) J a)=false;rw[eU,gA];exact(a0 0 T _ _).trans (by rw[a8,a8];exact(h₂ a).2)⟩
     exact((show ∀ u1 v1 u2 v2 p1 q1 p2 q2,u1=u2->v1=v2->(w 0 T).ag m u1 v1 p1 q1=(w 0 T).ag m u2 v2 p2 q2 by rintro _ _ _ _ _ _ _ _ rfl rfl;rfl) _ _ _ _ _ _ _ _ eU.symm gA.symm).trans (((show ∀(u v:au X _) p1 q1 p2 q2,u=v->u.ag m G J p1 q1=v.ag m G J p2 q2 by rintro _ _ _ _ _ _ rfl;rfl) (C.map (lF M).op (w 0 T)) (C.map (lF 0).op (w r f)) k1 k2 (fun a b=>H▸k1 a b) (fun a=>⟨(k2 a).1,H▸(k2 a).2⟩) H).trans ((show ∀ u1 v1 u2 v2 p1 q1 p2 q2,u1=u2->v1=v2->(w r f).ag m u1 v1 p1 q1=(w r f).ag m u2 v2 p2 q2 by rintro _ _ _ _ _ _ _ _ rfl rfl;rfl) _ _ _ _ _ _ _ _ hY hZ))
def aw(X:mP):(aq X).Subcomplex where
 obj n:={s:au X n.unop.len |
  ∀i j:Fin (n.unop.len+1),s.ab i=true->s.ab j=true->s.aa i j=true}
 map θ _ hs i j hi hj:=hs (θ.unop.toOrderHom i) (θ.unop.toOrderHom j) hi hj
def cX(X:mP):(aw X:mP).Subcomplex:=(aC X).preimage (aw X).ι
def aX{X:mP}{n:ℕ}(s:au X n):ℕ:=(lz fun i:Fin (n+1)=>s.ab i=true).card
lemma dw{X:mP}{n:ℕ}(s:au X (n+1))(r:Fin (n+2)):aX ((aq X).δ r s)+(if s.ab r=true then 1 else 0)=aX s:=by
 dsimp only[aX];let S:=lz fun i:Fin (n+2)=>s.ab i=true;let T:=Finset.image r.succAbove (lz fun a:Fin (n+1)=>s.ab (r.succAbove a)=true);have g:T.card=(lz fun a:Fin (n+1)=>s.ab (r.succAbove a)=true).card:=Finset.card_image_of_injective _ kE;change(lz fun a:Fin (n+1)=>s.ab (r.succAbove a)=true).card+_=S.card;rw[<-g];by_cases d:s.ab r=true
 · rw[zM d];have l:S=insert r T:=by
    ext i;simp only[S,T,mem_filter,mem_univ,true_and,Finset.mem_insert,Finset.mem_image];by_cases c:i=r
    · subst c;exact⟨fun _=>mX rfl,fun _=>d⟩
    · obtain⟨a,rfl⟩:=Fin.exists_succAbove_eq c
      exact⟨fun h=>mY ⟨a,h,rfl⟩,fun h=>by
       rcases h with he|⟨b,f,e⟩
       · exact mG (c he)
       · rwa[<-kE e]⟩
   have j:r∉T:=by{simp only[T,Finset.mem_image,not_exists,not_and];intro a _;exact l4 r a}
   rw[l,Finset.card_insert_of_notMem j]
 · rw[zN d,Nat.add_zero];have k:S=T:=Finset.ext fun i=>by
    simp only[S,T,mem_filter,mem_univ,true_and,Finset.mem_image];by_cases c:i=r
    · subst i;exact⟨fun h=>(d h).elim,fun⟨a,_,m⟩=>(l4 r a m).elim⟩
    · obtain⟨a,rfl⟩:=Fin.exists_succAbove_eq c;exact⟨fun h=>⟨a,h,rfl⟩,fun⟨b,f,e⟩=>kE e▸f⟩
   rw[k]
lemma cq{X:mP}{n:ℕ}(s:au X n)(l:s∉(aw X).obj (op ⦋n⦌)):∃(a xX d:Fin (n+1)),a≤xX∧xX<d∧(∀i,i<a->s.ab i=false)∧(∀i,a≤ i->i≤xX->s.aa a i=true)∧(∀i,xX< i->s.aa a i=false)∧(∀i,xX< i->i<d->s.ab i=false)∧s.ab d=true:=by
 have u:∃i:Fin (n+1),s.ab i=true:=by{by_contra b;refine l fun i _ c _=>mG (b ⟨i,c⟩)}
 let S1:=lz fun i:Fin (n+1)=>s.ab i=true;have o:S1.Nonempty:=by obtain⟨i,c⟩:=u;exact⟨i,la ⟨l9 _,c⟩⟩
 let a:Fin (n+1):=S1.min' o;have r:s.ab a=true:=(lm (min'_mem S1 o)).2;let B1:=lz fun i:Fin (n+1)=>s.aa a i=true;have m:B1.Nonempty:=⟨a,la ⟨l9 _,(s.ac a).trans r⟩⟩;let xX:Fin (n+1):=B1.max' m;have e:s.aa a xX=true:=(lm (Finset.max'_mem B1 m)).2;let S2:=lz fun i:Fin (n+1)=>xX< i∧s.ab i=true
 have p:S2.Nonempty:=by
  by_contra b
  rw[Finset.not_nonempty_iff_eq_empty] at b;refine l fun i j c t=>?_
  have f:s.aa a i=true:=by
   have k:a≤ i:=min'_le S1 i (la ⟨l9 _,c⟩);have h:i≤xX:=by
    by_contra g
    have:i∈S2:=la ⟨l9 _,lt_of_not_ge g,c⟩;rw[b] at this;exact Finset.notMem_empty i this
   exact s.af a i xX k h e
  have v:s.aa a j=true:=by
   have y:a≤j:=min'_le S1 j (la ⟨l9 _,t⟩);have x:j≤xX:=by
    by_contra g
    have:j∈S2:=la ⟨l9 _,lt_of_not_ge g,t⟩;rw[b] at this;exact Finset.notMem_empty j this
   exact s.af a j xX y x e
  exact s.ae i a j ((s.ad i a).trans f) v
 let d:Fin (n+1):=S2.min' p;have q:=(lm (min'_mem S2 p)).2;refine⟨a,xX,d,Finset.le_max' B1 a (la
  ⟨l9 _,(s.ac a).trans r⟩),q.1,fun i c=>k9 fun b=>mu (min'_le S1 i (la ⟨l9 _,b⟩)) c,fun i k h=>s.af a i xX k h e,fun i c=>k9 fun b=>mu (Finset.le_max' B1 i (la ⟨l9 _,b⟩)) c,fun i f w=>k9 fun b=>mu (min'_le S2 i (la ⟨l9 _,f,b⟩)) w,q.2⟩
def b5{X:mP}{n:ℕ}(s:au X n)(a:s∉(aw X).obj (op ⦋n⦌)):Fin (n+1):=lZ (k8 (k8
  (cq s a)))
def d9{X:mP}{n:ℕ}(s:au X n)(a:s∉(aw X).obj (op ⦋n⦌)):Fin (n+1):=lZ (k8 (cq s a))
def f4{X:mP}{n:ℕ}(s:au X n)(a:s∉(aw X).obj (op ⦋n⦌)):Fin (n+1):=lZ (cq s a)
lemma fF{X:mP}{n:ℕ}(s:au X n)(a:s∉(aw X).obj (op ⦋n⦌)):f4 s a≤d9 s a∧d9 s a<b5 s a∧(∀i,i<f4 s a->s.ab i=false)∧(∀i,f4 s a≤ i->i≤d9 s a->s.aa (f4 s a) i=true)∧(∀i,d9 s a< i->s.aa (f4 s a) i=false)∧(∀i,d9 s a< i->i<b5 s a->s.ab i=false)∧s.ab (b5 s a)=true:=k8 (k8 (k8
  (cq s a)))
lemma jc{X:mP}{n:ℕ}(s:au X n)(a:s∉(aw X).obj (op ⦋n⦌)){wA xX wI:Fin (n+1)}(b:wA≤xX)(yL:xX<wI)(h:∀i,i<wA->s.ab i=false)(d:∀i,wA≤ i->i≤xX->s.aa wA i=true)(j:∀i,xX< i->s.aa wA i=false)(k:∀i,xX< i->i<wI->s.ab i=false)(l:s.ab wI=true):f4 s a=wA∧d9 s a=xX∧b5 s a=wI:=by
 obtain⟨c,f,p,e,q,r,t⟩:=fF s a;have o:f4 s a=wA:=by
  rcases lt_trichotomy (f4 s a) wA with g|g|g
  · exact mG (l3 (kk (av s (e _ (mU _) c)) (h _ g)))
  · exact g
  · exact mG (l3 (kk (av s (d _ (mU _) b)) (p _ g)))
 subst o;have m:d9 s a=xX:=by
  rcases lt_trichotomy (d9 s a) xX with g|g|g
  · exact mG (l3 (kk (d _ b (mU _)) (q _ g)))
  · exact g
  · exact mG (l3 (kk (e _ c (mU _)) (j _ g)))
 subst m;refine⟨rfl,rfl,?_⟩
 rcases lt_trichotomy (b5 s a) wI with g|g|g
 · exact mG (l3 (kk t (k _ f g)))
 · exact g
 · exact mG (l3 (kk l (r _ yL g)))
lemma d4{X:mP}{m n:ℕ}(s:au X n){a b c d:Fin (m+1) →o Fin (n+1)}{wA wQ wP wR}(e:a=b)(f:c=d):s.ag m a c wA wQ=s.ag m b d wP wR:=by subst e;subst f;rfl
lemma h9{X:mP}{n:ℕ}{x y:X _⦋n⦌}(h:S.mk x=S.mk y):x=y:=by cases h;rfl
def bQ{m n:ℕ}(c:ℕ)(g:c+1<n+1)(ψ:Fin (m+1) →o Fin (n+1)):Fin (m+1) →o Fin (n+1):=⟨fun a=>if(ψ a).1=c then ⟨c+1,g⟩ else ψ a,fun a b f=>by
  have:(ψ a).1≤(ψ b).1:=ψ.monotone f;dsimp only;by_cases d:(ψ a).1=c<;>by_cases e:(ψ b).1=c
  · simp[d,e]
  · rw[zM d,zN e];change c+1≤(ψ b).1;omega
  · rw[zN d,zM e];change(ψ a).1≤c+1;omega
  · rw[zN d,zN e];exact this⟩
lemma f7{m n:ℕ}(b:ℕ)(c:b+1<n+1)(ψ:Fin (m+1) →o Fin (n+1))(a:Fin (m+1)):bQ b c ψ a=if(ψ a).1=b then ⟨b+1,c⟩ else ψ a:=rfl
lemma c4{m n:ℕ}(b:ℕ)(c:b+1<n+1)(ψ:Fin (m+1) →o Fin (n+1))(a:Fin (m+1)):(bQ b c ψ a).1=if(ψ a).1=b then b+1 else (ψ a).1:=by
 rw[f7];split_ifs<;>rfl
def ex{X:mP}{n:ℕ}(s:au X n)(y9:s∉(aw X).obj (op ⦋n⦌)):Prop:=∃hgap:(d9 s y9).1+1<(b5 s y9).1,∀(m:ℕ) (b d:Fin (m+1) →o Fin (n+1)) h₁ h₂,s.ag m b d h₁ h₂=s.ag m b (bQ ((b5 s y9).1-1) (by omega) d) h₁
   (fun a=>by
    obtain⟨t,r,k,l,p,q,u⟩:=fF s y9;rw[f7];split_ifs with g
    · refine⟨by
      change(b a).1≤(b5 s y9).1-1+1;have:(b a).1≤(d a).1:=(h₂ a).1;omega,?_⟩
      have e:=av s (h₁ a a)
      have h:b a≤d9 s y9:=by
       by_contra c
       have i:b a<b5 s y9:=by{have:(b a).1≤(d a).1:=(h₂ a).1;change(b a).1<(b5 s y9).1;omega}
       exact l3 (kk e (q _ (lt_of_not_ge c) i))
      have f:f4 s y9≤b a:=by{by_contra c;exact l3 (kk e (k _ (lt_of_not_ge c)))}
      apply k9;intro j
      exact l3 (kk (s.ae _ _ _ (l _ f h) j) (p _ (by change(d9 s y9).1<(b5 s y9).1-1+1;omega)))
    · exact h₂ a)
def br{X:mP}{n:ℕ}(u:au X n)(j:Fin (n+1))(y:∀i:Fin (n+1),i<j->u.aa i j=false):au X (n+1):=
 let σ:Fin (n+2) →o Fin (n+1):=(j7 (lG j))
 have x:∀i:Fin (n+2),i<j.castSucc->σ i<j:=fun i d=>by{change(j.predAbove i).1<j.1;rw[kR _ _ (zI d j.castSucc_lt_succ)];exact d}
 have w:σ j.castSucc=j:=mT (by change(j.predAbove j.castSucc).1=j.1;rw[kR _ _ j.castSucc_lt_succ];rfl)
 {ab:=fun i=>if i=j.castSucc then false else u.ab (σ i)
  aa:=fun i k=>if i=j.castSucc∨k=j.castSucc then false else u.aa (σ i) (σ k)
  ac:=fun i=>by
   by_cases h:i=j.castSucc
   · simp[h]
   · rw[zN (by rintro(c|c)<;>exact h c),zN h];exact u.ac _
  ad:=fun i k=>by
   by_cases d:i=j.castSucc<;>by_cases f:k=j.castSucc <;>
    simp[d,f,u.ad]
  ae:=fun i k l e v=>by
   by_cases d:i=j.castSucc; · simp[d] at e
   by_cases f:k=j.castSucc; · simp[f] at e
   by_cases g:l=j.castSucc; · simp[g] at v
   simp only[d,f,g,or_self, ↓reduceIte] at e v ⊢;exact u.ae _ _ _ e v
  af:=fun i k l s A h=>by
   by_cases d:i=j.castSucc; · simp[d] at h
   by_cases g:l=j.castSucc; · simp[g] at h
   simp only[d,g,or_self, ↓reduceIte] at h;by_cases f:k=j.castSucc
   · subst f
     have e:=u.af _ (σ j.castSucc) _ (σ.monotone s) (σ.monotone A) h;rw[w,y _ (x i (mh s d))] at e;cases e
   · simp only[d,f,or_self, ↓reduceIte]
     exact u.af _ _ _ (σ.monotone s) (σ.monotone A) h
  ag:=fun m p q z r=>u.ag m (σ.comp p) (σ.comp q)
   (fun a b=>by have:=z a b;split_ifs at this;exact this)
   (fun a=>⟨σ.monotone (r a).1,by
    have B:p a≠j.castSucc:=fun c=>by have:=z a a;simp[c] at this
    by_cases t:q a=j.castSucc
    · change u.aa (σ (p a)) (σ (q a))=false
      rw[t,w];exact y _ (x _ (mh (t▸(r a).1) B))
    · have:=(r a).2;rwa[zN (by rintro(c|c);exact B c;exact t c)] at this⟩)
  aj:=fun C D E p q _ _=>(d4 u rfl rfl).trans (u.aj C D E (σ.comp p) (σ.comp q) _ _)}
lemma fr{n m:ℕ}(l:m≤n)(a:⦋n+1⦌⟶⦋m⦌):∃r:Fin (n+1),j7 a r.castSucc=j7 a r.succ:=by
 by_contra i
 have h:StrictMono (j7 a):=Fin.strictMono_iff_lt_succ.mpr fun r=>mh ((j8 a) (mS r.castSucc_lt_succ)) fun e=>i ⟨r,e⟩
 have g:∀k:Fin (n+2),k.1≤(j7 a k).1:=fun⟨b,d⟩=>by
  induction b with
  | zero=>exact mz _
  | succ b ih=>
   have c:b<n+2:=Nat.lt_of_succ_lt d;have f:(j7 a ⟨b,c⟩).1<(j7 a ⟨b+1,d⟩).1:=h (show(⟨b,c⟩:Fin (n+2))<⟨b+1,d⟩ from lS b);exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih c) f)
 have f:n+1≤(j7 a (last (n+1))).1:=g (last (n+1));have j:(j7 a (last (n+1))).1<m+1:=(j7 a (last (n+1))).2;omega
lemma aD{n:ℕ}(r:Fin (n+1))(z:Fin (n+2)):(r.predAbove z).1=if z.1≤r.1 then z.1 else z.1-1:=by
 by_cases h:z.1≤r.1
 · rw[zM h,kR _ _ (by change z.1<r.1+1;omega)];rfl
 · rw[zN h,kH _ _ (by change r.1<z.1;omega)];rfl
lemma aE{n:ℕ}(r:Fin (n+2))(z:Fin (n+1)):(r.succAbove z).1=if z.1<r.1 then z.1 else z.1+1:=by
 by_cases h:z.1<r.1
 · rw[zM h,kF _ _ h];rfl
 · rw[zN h,kG _ _ (mc (show r.1≤z.1 by omega))];rfl
lemma fl{n m:ℕ}(β:⦋n+1⦌⟶⦋m⦌)(r:Fin (n+1))(e:β.toOrderHom r.castSucc=β.toOrderHom r.succ): β=lG r≫lF r.castSucc≫β:=kb (fun a=>by
  change β.toOrderHom a=β.toOrderHom (r.castSucc.succAbove (r.predAbove a));have c:=aD r a;have b:=aE r.castSucc (r.predAbove a);change(r.castSucc.succAbove (r.predAbove a)).1=if(r.predAbove a).1<r.1 then _ else _ at b
  by_cases d:a=r.castSucc
  · subst d
    have:r.castSucc.succAbove (r.predAbove r.castSucc)=r.succ:=mT (by rw[b,c];dsimp;simp)
    rw[this];exact e
  · congr 1;apply mT
    have:a.1≠r.1:=l6 d;rw[b];split_ifs at c ⊢<;>omega)
lemma fW{X:mP}{n m:ℕ}(w:X _⦋n+1⦌)(α:⦋n+1⦌⟶⦋m⦌)(d:X _⦋m⦌)(a:X.map α.op d=w)(r:Fin (n+1))(c:α.toOrderHom r.castSucc=α.toOrderHom r.succ):X.δ r.castSucc w=X.δ r.succ w:=by
 have b:lF r.castSucc≫α=lF r.succ≫α:=by
  conv_rhs=>rw[fl α r c]
  rw[<-z1,SimplexCategory.δ_comp_σ_succ,lU]
 change X.map _ w=X.map _ w;rw[<-a,<-kZ,<-kZ,<-op_comp,<-op_comp,b]
lemma fd{X:mP}{n m:ℕ}(w:X _⦋n+1⦌)(j r:Fin (n+1))(k:r≠j)(l:r.succ≠j.castSucc)(b:⦋n+1⦌⟶⦋m⦌)(τ:X _⦋m⦌)(p:X.map b.op τ=w)(t:j7 b r.castSucc=j7 b r.succ)(i:X.δ j.castSucc w∈X.nonDegenerate n):False:=by
 have u:r.1≠j.1:=l6 k;have v:r.1+1≠j.1:=l6 l;rcases n with _|n'
 · have:r.1<1:=r.2;have:j.1<1:=j.2;omega
 have y:r.1<n'+2:=r.2;have x:j.1<n'+2:=j.2;let a:Fin (n'+1):=if h:r.1<j.1 then ⟨r.1,by omega⟩ else ⟨r.1-1,by omega⟩
 have e:a.1=if r.1<j.1 then r.1 else r.1-1:=by{dsimp only[a];split_ifs<;>rfl}
 let d:⦋n'+1⦌⟶⦋m⦌:=lF j.castSucc≫b;have g:j7 d a.castSucc=j7 d a.succ:=by
  change(j7 b) (j.castSucc.succAbove a.castSucc)=(j7 b) (j.castSucc.succAbove a.succ)
  have q:j.castSucc.succAbove a.castSucc=r.castSucc:=mT (by
   have c:=aE j.castSucc a.castSucc;change(j.castSucc.succAbove a.castSucc).1=if a.1<j.1 then a.1 else a.1+1 at c;change(j.castSucc.succAbove a.castSucc).1=r.1;rw[c,e];split_ifs<;>omega)
  have s:j.castSucc.succAbove a.succ=r.succ:=mT (by
   have c:=aE j.castSucc a.succ;change(j.castSucc.succAbove a.succ).1=if a.1+1<j.1 then a.1+1 else a.1+2 at c;change(j.castSucc.succAbove a.succ).1=r.1+1;rw[c,e];split_ifs<;>omega)
  rw[q,s];exact t
 have f:X.δ j.castSucc w=X.map d.op τ:=by{change X.map _ w=_;rw[<-p,<-kZ];rfl}
 have o:X.δ j.castSucc w=X.σ a (X.δ a.castSucc (X.δ j.castSucc w)):=by
  conv_lhs=>rw[f,fl d a g]
  simp only[op_comp,Functor.map_comp_apply,<-f];rfl
 exact(X.mem_nonDegenerate_iff_notMem_degenerate _).mp i (o▸X.σ_mem_degenerate a _)
lemma ci{X:mP}{n:ℕ}(u:au X n)(a:u∉(aw X).obj (op ⦋n⦌)):∀i<b5 u a,u.aa i (b5 u a)=false:=fun i h=>by
 obtain⟨_,g,j,k,l,m,_⟩:=fF u a;apply k9;intro e;have b:=av u e;by_cases d:d9 u a< i
 · exact l3 (kk b (m i d h))
 · have f:f4 u a≤ i:=by
    by_contra c;exact l3 (kk b (j i (lt_of_not_ge c)))
   exact l3 (kk (u.ae _ i _ (k i f (zJ d)) e) (l _ g))
lemma be{X:mP}{n:ℕ}(u:au X n)(j:Fin (n+1))(g:∀i<j,u.aa i j=false):(aq X).δ j.castSucc (br u j g)=u:=by
 have c:∀a:Fin (n+1),(j7 (lG j)) (j.castSucc.succAbove a)=a:=fun a=>mR (fun f:⦋n⦌⟶⦋n⦌=>j7 f a) (kB (i:=j));refine bb (y0 fun a=>show(if j.castSucc.succAbove a=j.castSucc then false else _)=_ from (zN (l4 j.castSucc a)).trans (mR u.ab (c a))) (y0 fun a=>y0 fun b=>show(if j.castSucc.succAbove a=j.castSucc∨j.castSucc.succAbove b=j.castSucc then false else _)=_ from (zN (not_or.mpr ⟨l4 j.castSucc a,l4 j.castSucc b⟩)).trans (zQ u.aa (c a) (c b))) fun m d e _ _=>d4 u (ka (fun a=>show(j7 (lG j)) (j.castSucc.succAbove (d a))=d a from c (d a))) (ka (fun a=>show(j7 (lG j)) (j.castSucc.succAbove (e a))=e a from c (e a)))
lemma dY{X:mP}{n:ℕ}(u:au X n)(a:u∉(aw X).obj (op ⦋n⦌)):br u (b5 u a) (ci u a)∉(aw X).obj (op ⦋n+1⦌):=fun b=>a (be u (b5 u a) (ci u a)▸(aw X).map (lF _).op b)
lemma e7{X:mP}{n:ℕ}(u:au X n)(a:u∉(aw X).obj (op ⦋n⦌)):let w:=br u (b5 u a) (ci u a);let l:=dY u a
 f4 w l=(f4 u a).castSucc∧d9 w l=(d9 u a).castSucc∧b5 w l=(b5 u a).succ:=by
 obtain⟨h,d,t,v,x,y,z⟩:=fF u a;let j:=b5 u a;have f:∀i:Fin (n+2),(s:i<j.castSucc)->(j7 (lG j)) i=⟨i.1,Nat.lt_trans (Fin.lt_def.mp s) j.2⟩:=fun i e=>mT ((aD j i).trans (zM (mS e)))
 refine jc _ _ (Fin.castSucc_le_castSucc_iff.mpr h) (zI (Fin.castSucc_lt_castSucc_iff.mpr d) j.castSucc_lt_succ) (fun i e=>by
  have b:i<j.castSucc:=zI e (Fin.castSucc_lt_castSucc_iff.mpr (mi h d));dsimp[br];rw[zN (ne_of_lt b),f i b];exact t _ e)
  (fun i r m=>by
   have g:(f4 u a).castSucc<j.castSucc:=Fin.castSucc_lt_castSucc_iff.mpr (mi h d);have b:i<j.castSucc:=mi m (Fin.castSucc_lt_castSucc_iff.mpr d);dsimp[br];rw[zN (by rintro(c|c);exact ne_of_lt g c;exact ne_of_lt b c),f _ g,f _ b];exact v _ r m)
  (fun i e=>by
   have g:(f4 u a).castSucc<j.castSucc:=Fin.castSucc_lt_castSucc_iff.mpr (mi h d);dsimp[br];by_cases b:i=j.castSucc
   · exact zM (mY b)
   · have q:¬((f4 u a).castSucc=j.castSucc∨i=j.castSucc):=not_or.mpr ⟨ne_of_lt g,b⟩
     refine(zN q).trans ?_;rw[f _ g];apply x
     change(d9 u a).1<(j.predAbove i).1;rw[aD];have:(d9 u a).1<j.1:=d;have:(d9 u a).1< i.1:=e;have:i.1≠j.1:=l6 b;split_ifs<;>omega)
  (fun i p b=>by
   dsimp[br];by_cases k:i=j.castSucc; · exact zM k
   have o:i<j.castSucc:=mh (by change i.1≤j.1;have:i.1<j.1+1:=b;omega) k
   rw[zN k,f i o];exact y _ p o)
  (by
   dsimp[br];rw[zN (ne_of_gt j.castSucc_lt_succ)];have:(j7 (lG j)) j.succ=j:=mT ((aD j j.succ).trans (zN (by change ¬j.1+1≤j.1;omega)))
   rw[this];exact z)
lemma gI{X:mP}{n:ℕ}(u:au X n)(b:u∉(aw X).obj (op ⦋n⦌)):ex (br u (b5 u b) (ci u b)) (dY u b):=by
 obtain⟨_,f,d⟩:=e7 u b;have g:(d9 u b).1<(b5 u b).1:=(fF u b).2.1;refine⟨by rw[f,d];change(d9 u b).1+1<(b5 u b).1+1;omega,fun m h c _ _=>?_⟩
 refine d4 u rfl (ka (fun a=>mT (by
  change((b5 u b).predAbove (c a)).1=((b5 u b).predAbove (bQ _ _ c a)).1;have e:(b5 _ (dY u b)).1=(b5 u b).1+1:=mR Fin.val d;rw[aD,aD,c4,e];have:=(c a).2;have:=(b5 u b).2;split_ifs<;>omega)))
lemma g6{X:mP}{n:ℕ}(u:au X n)(y9:u∉(aw X).obj (op ⦋n⦌))(z:u∈(aq X).nonDegenerate n)(A:¬ex u y9):br u (b5 u y9) (ci u y9)∈(aq X).nonDegenerate (n+1):=by
 let j:=b5 u y9;let w:=br u j (ci u y9);obtain⟨C,B,_,E,_,F,G⟩:=fF u y9;intro t;rcases((aq X).mem_degenerate_iff _).mp t with⟨m,hm,α,_,τ,xF⟩;obtain⟨r,h⟩:=fr (by omega) α
 have s:w.ab r.castSucc=w.ab r.succ:=by{have x:(aq X).map α.op τ=w:=xF;rw[<-x];exact mR τ.ab h}
 by_cases p:r=j
 · subst r;have f:w.ab j.castSucc=false:=by dsimp[w,br];exact zM rfl
   have g:w.ab j.succ=true:=by{dsimp[w,br];rw[zN (ne_of_gt j.castSucc_lt_succ)];exact(mR u.ab (mT ((aD j j.succ).trans (by simp only[val_succ];split_ifs<;>omega)))).trans G}
   exact l3 (kk f (s.trans g))
 · by_cases b:r.succ=j.castSucc
   · have H:r.1+1=j.1:=mR Fin.val b;have v:(d9 u y9).1+1<j.1:=by
      have:(d9 u y9).1<j.1:=B;by_contra c;have f:w.ab r.castSucc=true:=by{dsimp[w,br];rw[zN (by intro e;exact p (Fin.castSucc_inj.mp e))];have D:j.predAbove r.castSucc=d9 u y9:=mT ((aD j r.castSucc).trans (by simp only[val_castSucc];rw[zM (by omega)];omega));change u.ab (j.predAbove r.castSucc)=true;rw[D];exact av u ((u.ad _ _).trans (E _ C (mU _)))}
      have g:w.ab r.succ=false:=by rw[b];dsimp[w,br];exact zM rfl
      exact l3 (kk f (s.trans g))
     have l:u=(aq X).δ r.castSucc w:=kk (be u j (ci u y9)) (b▸(fW w α τ xF r h).symm);refine A ⟨v,fun q d i o y=>?_⟩
     have k:∀a:Fin (n+1),(j7 (lG j)) (r.castSucc.succAbove a)=if a.1=j.1-1 then ⟨j.1-1+1,by
      omega⟩ else a:=fun a=>mT (by
      change(j.predAbove (r.castSucc.succAbove a)).1=_;rw[aD,aE];have:=a.2;have:=r.2;have:=j.2;simp only[val_castSucc] at* ;split_ifs <;>(try dsimp)<;>omega)
     refine(show u.ag q d i o y=((aq X).δ r.castSucc w).ag q d i (by rwa[<-l]) (by rwa[<-l]) by congr 1).trans ?_
     refine d4 u (ka (fun a=>(k (d a)).trans (zN fun I=>?_))) (ka (fun a=>(k (i a)).trans (by change _=if _ then _ else _;rfl)))
     exact l3 (kk (av u (o a a)) (F (d a) (md (by omega)) (md (by omega))))
   · exact fd w j r p b α τ xF h (by rw[be];exact z)
lemma cc{d:ℕ}(k:Fin (d+1))(i:Fin (d+2)):k.castSucc.succAbove ((j7 (lG k)) i)=if i.1=k.1 then k.succ else i:=mT (by change(k.castSucc.succAbove (k.predAbove i)).1=_;rw[aE,aD];have:k.1<d+1:=k.2;have:i.1<d+2:=i.2;split_ifs<;>simp_all [val_succ]<;>omega)
lemma iZ{X:mP}{d:ℕ}(k:Fin (d+1)){u:au X d}(v:u∈(aq X).degenerate d)(p:∀(d':ℕ)(e:d=d'+1) (h:Fin (d'+2)),h.1=k.1->∀m (c:⦋d'+1⦌⟶⦋m⦌) (j:au X m),(aq X).map c.op j=e▸u->∀(r:Fin (d'+1)) (g:Fin (d'+2)),j7 c r.castSucc=j7 c r.succ->g.1=(if r.1<h.1 then r.1 else r.1+1)->g.1≠h.1->(∀x y,r.predAbove x=r.predAbove y->j7 c x=j7 c y)->(∀a b:Fin (d'+3),g.predAbove a=g.predAbove b->r.predAbove (h.predAbove a)=r.predAbove (h.predAbove b))->False):False:=by
 rcases((aq X).mem_degenerate_iff _).mp v with⟨m,hm,c,_,j,xF⟩
 rcases d with _|d'; · omega
 obtain⟨r,n⟩:=fr (by omega) c;let g:Fin (d'+2):=⟨if r.1<k.1 then r.1 else r.1+1,by have:=r.2;split_ifs<;>omega⟩
 have i:g.1=if r.1<k.1 then r.1 else r.1+1:=rfl;refine p d' rfl k rfl m c j xF r g n i (by rw[i];split_ifs<;>omega)
  (fun x y s=>by
   have l:=fun z=>mR (fun f:⦋d'+1⦌⟶⦋m⦌=>j7 f z) (fl c r n);exact(l x).trans ((mR (fun t=>j7 c (r.castSucc.succAbove t)) s).trans (l y).symm))
  fun a b q=>mT (by
   have o:=mR Fin.val q;rw[aD,aD,i] at o;rw[aD r,aD r,aD k a,aD k b];split_ifs at o ⊢<;>omega)
lemma fI{X:mP}{d:ℕ}(w:au X (d+1))(g:w∈(aq X).nonDegenerate (d+1))(r:Fin (d+1))(i:w.ab r.castSucc=w.ab r.succ)(hb:w.ab r.castSucc=true->w.aa r.castSucc r.succ=true)(h:∀(m:ℕ) (b c e f:Fin (m+1) →o Fin (d+2)) x9 xA xB xC,(∀a,(j7 (lG r)) (b a)=(j7 (lG r)) (c a))->(∀a,(j7 (lG r)) (e a)=(j7 (lG r)) (f a))->w.ag m b e x9 xB=w.ag m c f xA xC):False:=((kn _ _).mp g)
  (dE w r i hb h▸(aq X).σ_mem_degenerate r _)
lemma gN{d:ℕ}(k:Fin (d+1)){a b:Fin (d+2)}{r:Fin (d+1)}(g:r.1=k.1-1)(f:1≤k.1)(e:r.predAbove a=r.predAbove b):(if(k.predAbove a).1=k.1-1 then k.1-1+1 else (k.predAbove a).1)=(if(k.predAbove b).1=k.1-1 then k.1-1+1 else (k.predAbove b).1):=by
 have c:=mR Fin.val e;rw[aD,aD] at c;rw[aD k a,aD k b];have:=a.2;have:=b.2;have:=k.2;split_ifs at c ⊢<;>omega
lemma cg{X:mP}{n q:ℕ}{d e:au X n}(c:d=e)(φ ψ:Fin (q+1) →o Fin (n+1)) a b:d.ag q φ ψ a b=e.ag q φ ψ (by rwa[<-c]) (by rwa[<-c]):=by subst c;rfl
lemma iq{X:mP}{n:ℕ}(w:au X n)(hw:w∉(aw X).obj (op ⦋n⦌))(ak:w∈(aq X).nonDegenerate n)(cp:ex w hw):∃(d:ℕ) (O:n=d+1) (u:au X d) (g:u∉(aw X).obj (op ⦋d⦌)),u∈(aq X).nonDegenerate d∧¬ex u g∧br u (b5 u g) (ci u g)=O▸w:=by
 obtain⟨cA,bd⟩:=cp;obtain⟨N,cs,s1,s2,s3,F,R⟩:=fF w hw;have:(f4 w hw).1≤(d9 w hw).1:=N;rcases n with _|d; · omega
 let k0:Fin (d+1):=⟨(b5 w hw).1-1,by omega⟩;have W:k0.succ=b5 w hw:=mT (by change(b5 w hw).1-1+1=_;omega);let u:au X d:=(aq X).δ k0.castSucc w;let Q:Fin (d+1):=⟨(f4 w hw).1,by omega⟩;let E:Fin (d+1):=⟨(d9 w hw).1,by omega⟩;have D:k0.castSucc.succAbove k0=b5 w hw:=kG _ _ z9|>.trans W
 have x:k0.castSucc.succAbove Q=f4 w hw:=kF _ _ (show(f4 w hw).1<k0.1 by change _<_-1;omega);have I:k0.castSucc.succAbove E=d9 w hw:=kF _ _ (show(d9 w hw).1<k0.1 by change _<_-1;omega)
 have g:u∉(aw X).obj (op ⦋d⦌):=fun s=>l3 (kk (kk (zQ w.aa x D) (s Q k0 ((mR w.ab x).trans (av w (s2 _ z9 N))) ((mR w.ab D).trans R))) (s3 _ cs));have C:=kS k0.castSucc;have p:f4 u g=Q∧d9 u g=E∧b5 u g=k0:=jc u g N (show E.1<k0.1 by dsimp[E,k0];omega)
  (fun i y=>s1 _ (x▸C.lt_iff_lt.mpr y))
  (fun i a b=>(mR (w.aa · _) x).trans (s2 _ (x▸C.monotone a) (I▸C.monotone b)))
  (fun i y=>(mR (w.aa · _) x).trans (s3 _ (I▸C.lt_iff_lt.mpr y)))
  (fun i a b=>F _ (I▸C.lt_iff_lt.mpr a) (md (by change(k0.castSucc.succAbove i).1<(b5 w hw).1;rw[kF k0.castSucc i b];have:i.1<(b5 w hw).1-1:=b;change i.1<(b5 w hw).1;omega)))
  ((mR w.ab D).trans R)
 have Y:w.ab k0.castSucc=false:=F k0.castSucc (md (by change _<_-1;omega)) (md (by change _-1<_;omega))
 have G:∀B,br u k0 B=w:=fun B=>bb (y0 fun i=>by
  dsimp[br,u,aq];split_ifs with y
  · exact y▸Y.symm
  · change w.ab (k0.castSucc.succAbove ((j7 (lG k0)) i))=w.ab i;rw[cc,zN (show i.1≠k0.1 from l6 y)])
  (y0 fun i=>y0 fun l=>by
   dsimp[br,u,aq];split_ifs with h
   · symm;exact k9 fun c=>l3 ((h.elim (fun e=>e▸(av w c).symm) fun e=>e▸(av w ((w.ad _ _).trans c)).symm).trans Y)
   · rw[not_or] at h;change w.aa (k0.castSucc.succAbove ((j7 (lG k0)) i)) (k0.castSucc.succAbove ((j7 (lG k0)) l))=w.aa i l;rw[cc,cc,zN (show i.1≠k0.1 from l6 h.1),zN (show l.1≠k0.1 from l6 h.2)])
  fun q φ ψ b3 _=>(d4 w
   (ka (fun a=>(cc k0 (φ a)).trans (zN fun c=>by
    have:=b3 a a;dsimp[br] at this;rw[zM (mX (mT c))] at this;cases this)))
   (ka (fun a=>(cc k0 (ψ a)).trans (by
    rw[f7];split_ifs;exacts[W.trans (mT (by dsimp;omega)),rfl])))).trans (bd q φ ψ _ _).symm
 refine⟨d,rfl,u,g,fun O=>iZ k0 O (fun d' e k' cd m A k a0 r f hr b0 bs K H=>?_),fun⟨Z,ai⟩=>?_,(show ∀(j:Fin (d+1)) (_:j=k0) hj,br u j hj=w by rintro _ rfl hj;exact G hj) _ p.2.2 (ci u g)⟩
 · subst e;obtain rfl:k'=k0:=mT cd;have o:(aq X).map A.op k=u:=a0;have bL:f.1+1≠k0.1:=fun s=>by
    have J:r.succ=k0:=mT (by change r.1+1=k0.1;rw[b0] at s;split_ifs at s<;>omega);have ck:k.ab (j7 A r.castSucc)=true:=by{have:u.ab r.succ=true:=J.symm▸(mR w.ab D).trans R;rw[<-o] at this;exact hr.symm▸this}
    have cn:u.aa r.castSucc k0=true:=by rw[<-J,<-o];exact(mR (k.aa _) hr.symm).trans ((k.ac _).trans ck)
    exact l3 (kk cn (p.2.2▸ci u g r.castSucc (p.2.2.trans J.symm▸r.castSucc_lt_succ)))
   have B:∀i<k0,u.aa i k0=false:=p.2.2▸ci u g;have P:f.castSucc≠k0.castSucc:=l7 bs;have n2:f.succ≠k0.castSucc:=l7 bL;have he:=K _ _ (H f.castSucc f.succ (mT (by rw[aD,aD];split_ifs with a b;exacts[absurd b (Nat.not_le_of_gt (lS f.1)),(Nat.add_sub_cancel f.1 1).symm,absurd z9 a,absurd z9 a])))
   refine fI (br u k0 B) ((G B).symm▸ak) f (by dsimp[br];rw[zN P,zN n2,<-o];exact mR k.ab he)
    (fun t=>by
     dsimp[br] at t ⊢ ;rw[zN P] at t;rw[zN (not_or.mpr ⟨P,n2⟩),<-o];rw[<-o] at t;change k.ab (j7 A (k0.predAbove f.castSucc))=true at t;change k.aa (j7 A (k0.predAbove f.castSucc)) (j7 A (k0.predAbove f.succ))=true;rwa[<-he,k.ac])
    fun q S T U V _ _ _ _ L M=>by dsimp only[br];have o:(aq X).map A.op k=u:=a0;rw[cg o.symm,cg o.symm];exact d4 k (ka (fun a=>K _ _ (H _ _ (L a)))) (ka (fun a=>K _ _ (H _ _ (M a))))
 · rw[p.2.1,p.2.2] at Z;change(d9 w hw).1+1<k0.1 at Z;let f:Fin (d+1):=⟨k0.1-1,by omega⟩;have s:w.ab f.castSucc=false:=F _ (md (by change _<k0.1-1;omega)) (md (by have:k0.1=(b5 w hw).1-1:=rfl;change k0.1-1<(b5 w hw).1;omega));have t:w.ab f.succ=false:=F _ (md (by change _<k0.1-1+1;omega)) (md (by have:k0.1=(b5 w hw).1-1:=rfl;change k0.1-1+1<(b5 w hw).1;omega));refine fI w ak f (s.trans t.symm) (fun c=>mW (kk s c) ly) fun q S T U V p1 p2 _ _ L M=>?_
   have ar:=G (p.2.2▸ci u g);rw[cg ar.symm S U,cg ar.symm T V];dsimp[br];refine(ai q _ _ _ _).trans ((d4 u (ka (fun a=>mR k0.predAbove (mT ?_))) (ka (fun a=>mT ?_))).trans (ai q _ _ _ _).symm)
   · have ne:∀v,w.ab v=true->v.1≠f.1∧v.1≠f.1+1:=fun v z=>⟨fun e=>l3 (kk z ((mR w.ab (mT e:v=f.castSucc)).trans s)),fun e=>l3 (kk z ((mR w.ab (mT e:v=f.succ)).trans t))⟩
     obtain⟨a1,a2⟩:=ne _ (av w (p1 a a));obtain⟨b1,b2⟩:=ne _ (av w (p2 a a));have z:=mR Fin.val (L a);change(f.predAbove _).1=(f.predAbove _).1 at z;rw[aD,aD] at z;split_ifs at z<;>omega
   · rw[c4,c4,mR Fin.val p.2.2];exact gN k0 rfl (by omega) (M a)
def a4(X:mP):(aw X).PairingCore where
 ι:={u:(aw X).N // ¬ex u.simplex u.notMem}
 dim s:=s.1.dim
 simplex s:=br s.1.simplex (b5 s.1.simplex s.1.notMem) (ci s.1.simplex s.1.notMem)
 index s:=(b5 s.1.simplex s.1.notMem).castSucc
 nonDegenerate₁ s:=g6 s.1.simplex s.1.notMem s.1.nonDegenerate s.2
 nonDegenerate₂ s:=(be s.1.simplex _ _).symm▸s.1.nonDegenerate
 notMem₁ s:=dY s.1.simplex s.1.notMem
 notMem₂ s:=(be s.1.simplex _ _).symm▸s.1.notMem
 injective_type₁' {s t} h:=by
  rcases s with⟨s,hs⟩;rcases t with⟨t,ht⟩;obtain⟨g,a,q,f,rfl⟩:=s.mk_surjective;obtain⟨dt,ut,r,xQ,rfl⟩:=t.mk_surjective;obtain rfl:g=dt:=Nat.succ.inj (mR S.dim h);have i:=h9 h;clear h;rename' i=>h
  have p:b5 a f=b5 ut xQ:=l8 (by
   have c:=(e7 a f).2.2;have e:=(e7 ut xQ).2.2;dsimp at h c e;rw[<-c,<-e];congr 1)
  obtain rfl:a=ut:=(show ∀(m o:Fin (g+1)) (_:m=o) c e,br a m c=br ut o e->a=ut by
   rintro j _ rfl c e he;rw[<-be a j c,<-be ut j e,he])
   _ _ p _ _ h
  rfl
 injective_type₂' {s t} h:=by
  rw[be s.1.simplex,be t.1.simplex] at h;rwa[Subtype.ext_iff,Subcomplex.N.ext_iff,N.ext_iff]
 type₁_ne_type₂' s t h:=by
  rw[be t.1.simplex] at h;rcases s with⟨s,_⟩;rcases t with⟨t,ht⟩;obtain⟨g,a,_,f,rfl⟩:=s.mk_surjective;obtain⟨dt,ut,_,xQ,rfl⟩:=t.mk_surjective;obtain rfl:g+1=dt:=mR S.dim h;have i:=h9 h;clear h;rename' i=>h;dsimp at h ht;have:=gI a f;subst h;exact ht this
 surjective' x:=by
  obtain⟨n,w,l,b,rfl⟩:=x.mk_surjective;by_cases k:ex w b
  · rcases n with _|d
    · exact mG (by have:_+1<(b5 w b).1:=k.1;have:(b5 w b).1<1:=(b5 w b).2;omega)
    rcases iq w b l k with⟨d',xN,u,hu,xM,xO,yC⟩;obtain rfl:d=d':=Nat.succ.inj xN;exact⟨⟨Subcomplex.N.mk u xM hu,xO⟩,mX (mR S.mk yC.symm)⟩
  · exact⟨⟨Subcomplex.N.mk w l b,k⟩,mY (mR S.mk (be w _ _).symm)⟩
lemma iu{X:mP}{d:ℕ}(u:au X d)(h:u∉(aw X).obj (op ⦋d⦌))(r:Fin (d+2))(I:r≠(b5 u h).castSucc):let w:=br u (b5 u h) (ci u h)
 w.ab r=true∨∀hv:(aq X).δ r w∉(aw X).obj (op ⦋d⦌),ex ((aq X).δ r w) hv:=by
 let j:=b5 u h;let w:=br u j (ci u h);by_cases H:w.ab r=true; · exact mX H
 right;intro hv;have B:w.ab r=false:=k9 H;have o:=e7 u h;have f:=dY u h;obtain⟨D,Q,S,J,T,U,K⟩:=fF w f;have n:b5 w f≠r:=fun c=>by rw[<-c,K] at B;cases B
 have G:¬(f4 w f≤r∧r≤d9 w f):=fun⟨a,b⟩=>by{exact l3 (kk (av w ((w.ad _ _).trans (J r a b))) B)}
 let m:∀x:Fin (d+2),x≠r->Fin (d+1):=fun x t=>if g:x<r then ⟨x.1,by have:x.1<r.1:=g;omega⟩
  else ⟨x.1-1,by have:r.1<x.1:=mh (zJ g) (l6 t.symm);omega⟩
 have e:∀x t,r.succAbove (m x t)=x:=fun x t=>mT (by
  rw[aE];dsimp[m];have:=l6 t;have:=x.2;have:=r.2;split_ifs <;>(try dsimp) <;>(simp only[lt_def] at* ;omega))
 have l:f4 w f≠r:=fun c=>G ⟨c▸mU _,c▸D⟩;have p:d9 w f≠r:=fun c=>G ⟨c▸D,c▸mU _⟩;have C:=jc _ hv ((kS r).le_iff_le.mp (by rw[e _ l,e _ p];exact D))
  ((kS r).lt_iff_lt.mp (by rw[e _ p,e _ n];exact Q))
  (fun i F=>S _ (e _ l▸(kS r).lt_iff_lt.mpr F))
  (fun i a b=>by
   change w.aa (r.succAbove (m (f4 w f) l)) (r.succAbove i)=true;rw[e _ l];exact J _ (e _ l▸(kS r).monotone a) (e _ p▸(kS r).monotone b))
  (fun i F=>by
   change w.aa (r.succAbove (m (f4 w f) l)) (r.succAbove i)=false;rw[e _ l];exact T _ (e _ p▸(kS r).lt_iff_lt.mpr F))
  (fun i a b=>U _ (e _ p▸(kS r).lt_iff_lt.mpr a)
   (e _ n▸(kS r).lt_iff_lt.mpr b))
  (by change w.ab (r.succAbove (m (b5 w f) n))=true;rw[e _ n];exact K)
 have:(d9 u h).1<j.1:=(fF u h).2.1;have:r.1≠j.1:=l6 I;have:r.1≠j.1+1:=fun c=>n (by rw[o.2.2];exact mT c.symm)
 have N:(d9 _ hv).1+1<(b5 _ hv).1:=by{rw[C.2.1,C.2.2];dsimp[m];have W:(d9 w f).1=(d9 u h).1:=mR Fin.val o.2.1;have O:(b5 w f).1=j.1+1:=mR Fin.val o.2.2;split_ifs <;>(simp only[lt_def] at* ;omega)}
 refine⟨N,fun q V k E v=>((gI u h).2 q ((j9 (lF r)) V) ((j9 (lF r)) k) E (fun a=>⟨(kS r).monotone (v a).1,(v a).2⟩)).trans ?_⟩
 have P:(b5 _ hv).1=if j.1+1<r.1 then j.1+1 else j.1:=by{rw[C.2.2];dsimp[m];have O:(b5 w f).1=j.1+1:=mR Fin.val o.2.2;split_ifs <;>(simp only[lt_def] at* ;omega)}
 have L:∀(z A:ℕ) xR xS,z=j.1+1->A=(if j.1+1<r.1 then j.1+1 else j.1)->bQ (z-1) xR ((j9 (lF r)) k)=(lF r).op.unop.toOrderHom.comp (bQ (A-1) xS k):=by
  rintro z A xR xS e1 e2;ext a;have E:=(c4 (z-1) xR ((j9 (lF r)) k) a).trans (by have R:=aE r (k a);change(if(r.succAbove (k a)).1=_ then _ else (r.succAbove (k a)).1)=_;rw[R,e1]);have v:(((lF r).op.unop.toOrderHom.comp (bQ (A-1) xS k)) a).1=_:=(aE r _).trans (by rw[c4,e2]);refine E.trans (zZ ?_ v.symm)
  have:r.1≠j.1:=l6 I;have:r.1≠j.1+1:=fun c=>n (by rw[o.2.2];exact mT c.symm)
  have:=(k a).2;have:=r.2;have:=j.2;split_ifs<;>omega
 have M:∀(s:au X (d+1)) μ ν x y,((aq X).δ r s).ag q μ ν x y=s.ag q ((lF r).op.unop.toOrderHom.comp μ) ((lF r).op.unop.toOrderHom.comp ν) x (fun a=>⟨(kS r).monotone (y a).1,(y a).2⟩):=fun _ _ _ _ _=>rfl;rw[M];exact d4 w rfl (L _ _ _ _ (mR Fin.val o.2.2) P)
instance(X:mP):(a4 X).IsProper where
 isUniquelyCodimOneFace s:=(iff _ _).mpr ⟨(a4 X).index s,rfl,fun r j=>by
  by_contra d
  have a:(aq X).δ r ((a4 X).simplex s)=s.1.simplex:=(show(aq X).δ r ((a4 X).simplex s)=(aq X).δ ((a4 X).index s) ((a4 X).simplex s) from j).trans (be s.1.simplex (b5 s.1.simplex s.1.notMem) (ci s.1.simplex s.1.notMem));rcases iu s.1.simplex s.1.notMem r d with f|ht1
  · have i:=dw ((a4 X).simplex s) r
    have g:=dw ((a4 X).simplex s) ((a4 X).index s);have c:((a4 X).simplex s).ab ((a4 X).index s)=
     false:=if_pos (h:=instDecidableEqFin _ _ _) rfl
    have n:aX s.1.simplex+1=aX ((a4 X).simplex s):=(mR (fun k:ℕ=>k+1) (mR aX a.symm)).trans ((mR (fun k:ℕ=>aX _+k) (zM f).symm).trans i);have m:aX s.1.simplex=aX ((a4 X).simplex s):=(mR aX (be s.1.simplex (b5 s.1.simplex s.1.notMem) (ci s.1.simplex s.1.notMem)).symm).trans (kk (Nat.add_zero _) ((mR (aX _+·) (zN (by rw[c];exact ly)).symm).trans g))
    omega
  · have b:∀(v:au X s.1.dim)(e:v=s.1.simplex) (l:v∉(aw X).obj (op ⦋s.1.dim⦌)),ex v l->False:=by rintro _ rfl _ h;exact s.2 h
    exact b _ a (a.symm▸s.1.notMem) (ht1 _)⟩
instance(X:mP):(a4 X).IsInner where
 ne_zero s hc:=by
  have:(d9 s.1.simplex s.1.notMem).1<(b5 s.1.simplex s.1.notMem).1:=(fF s.1.simplex s.1.notMem).2.1;have:(b5 s.1.simplex s.1.notMem).1=0:=mR Fin.val hc;omega
 ne_last s hc:=by have a:(b5 s.1.simplex s.1.notMem).1=s.1.dim+1:=mR Fin.val hc;have b:(b5 s.1.simplex s.1.notMem).1<s.1.dim+1:=(b5 s.1.simplex s.1.notMem).2;omega
def jt(X:mP):(a4 X).WeakRankFunction ℕ where
 rank s:=aX s.1.simplex
 lt {s t} e xP:=by
  rcases e with⟨xL,xJ⟩;obtain⟨f,g,b⟩:=N.le_iff_exists_mono.mp xJ.le;dsimp[a4,Subcomplex.PairingCore.type₁,Subcomplex.PairingCore.type₂] at xP f g b;rcases s with⟨s1,xT⟩;rcases t with⟨t1,xU⟩;obtain⟨c,us,y,d,rfl⟩:=s1.mk_surjective;obtain⟨dt,ut,z,a,rfl⟩:=t1.mk_surjective;obtain rfl:c=dt:=xP;obtain⟨r,rfl⟩:=@eq_δ_of_mono c f g;have i:(aq X).δ r (br ut (b5 ut a) (ci ut a))=us:=b.trans (be us (b5 us d) (ci us d));clear b;rename' i=>b;have l:r≠(b5 ut a).castSucc:=fun p=>xL (by
   have:us=ut:=kk b (by rw[p];exact be ut _ _)
   subst this;rfl)
  rcases iu ut a r l with e|ht1
  · let wt:=br ut (b5 ut a) (ci ut a);have o:=dw wt r;have n:=dw wt (b5 ut a).castSucc;have m:wt.ab (b5 ut a).castSucc=false:=zM rfl;have x:aX us+1=aX wt:=(mR (fun k:ℕ=>k+1) (mR aX b.symm)).trans ((mR (fun k:ℕ=>aX _+k) (zM e).symm).trans o);have w:aX ut=aX wt:=by{have q:(aq X).δ (b5 ut a).castSucc wt=ut:=be _ _ _;simpa only[q,m,Bool.false_eq_true, ↓reduceIte,Nat.add_zero] using n}
    change aX us<aX ut;omega
  · have j:∀(v:au X c)(_:v=us) (u:v∉(aw X).obj (op ⦋c⦌)),ex v u->False:=by rintro _ rfl _ h;exact xT h
    exact mG (j _ b (b.symm▸d) (ht1 _))
lemma hO(X:mP):kJ (aw X).ι:=by
 have:(a4 X).IsRegular:=(jt X).isRegular;exact(a4 X).pairing.innerAnodyneExtensions
def aW{X:mP}{n:ℕ}(s:au X n)(j:ℕ):Prop:=∀(m:ℕ) (c d b:Fin (m+1) →o Fin (n+1)){x9 xA xB xC},(∀a:Fin (m+1),j≤(b a).1->c a=d a)->s.ag m c b x9 xB=s.ag m d b xA xC
lemma ez{X:mP}{n:ℕ}(s:au X n)(r:s∈(aw X).obj (op ⦋n⦌))(h:¬aW s (n+1)):∃(p b l:Fin (n+1)),p<b∧b.1+1≤l.1∧(∀i,s.ab i=true↔p≤ i∧i≤b)∧aW s l.1∧¬aW s (l.1+1):=by
 have v:∃i,s.ab i=true:=by{by_contra c;exact h fun _ B _ _ y _ _ _ _=>mG (c ⟨B 0,av s (y 0 0)⟩)}
 let S:=lz fun i:Fin (n+1)=>s.ab i=true
 have d:S.Nonempty:=by{obtain⟨i,g⟩:=v;exact⟨i,la ⟨l9 _,g⟩⟩}
 let p:=S.min' d;let b:=S.max' d;have A:s.ab p=true:=(lm (min'_mem S d)).2;have t:s.ab b=true:=(lm (Finset.max'_mem S d)).2;have j:∀i,s.ab i=true↔p≤ i∧i≤b:=fun i=>⟨fun g=>⟨min'_le S i (la ⟨l9 _,g⟩),Finset.le_max' S i (la ⟨l9 _,g⟩)⟩,fun⟨a,c⟩=>av s ((s.ad i p).trans (s.af p i b a c (r p b A t)))⟩
 have x:p<b:=mh (min'_le S b (Finset.max'_mem S d)) fun z=>h fun m φ₁ φ₂ ψ {x9 xA _ _} _=>by
  obtain rfl:φ₁=φ₂:=ka (fun a=>by
   have o:=(j _).mp (av s (x9 a a));have q:=(j _).mp (av s (xA a a));rw[<-z] at o q;exact(mD o.2 o.1).trans (mD q.2 q.1).symm)
  rfl
 have u:aW s (b.1+1):=fun m φ₁ φ₂ ψ {x9 _ xB _} xK=>by
  obtain rfl:φ₁=φ₂:=ka (fun a=>xK a (by
   have:b<ψ a:=bT s (r _ b (av s (x9 a a)) t) (xB a).1 (xB a).2;change b.1+1≤(ψ a).1;have:b.1<(ψ a).1:=this;omega))
  rfl
 let Q:ℕ->Prop:=fun k=>¬aW s k;have e:DecidablePred Q:=Classical.decPred Q;have f:∃k,Q k:=⟨n+1,h⟩;let k1:=@Nat.find Q e f;have w:¬aW s k1:=@Nat.find_spec Q e f;have D:k1≤n+1:=@Nat.find_min' Q e f (n+1) h;have C:b.1+1<k1:=by{by_contra c;exact w fun m φ₁ φ₂ ψ {x9 xA xB xC} xK=>@u m φ₁ φ₂ ψ x9 xA xB xC fun a E=>xK a (by omega)}
 exact⟨p,b,⟨k1-1,by omega⟩,x,by change b.1+1≤k1-1;omega,j,Classical.not_not.mp (@Nat.find_min Q e f (k1-1) (by omega)),by change ¬aW s (k1-1+1);rwa[show k1-1+1=k1 by omega]⟩
lemma bw{X:mP}{n:ℕ}(s:(aw X:mP) _⦋n⦌):s∉(cX X).obj (op ⦋n⦌)↔¬aW s.1 (n+1):=⟨fun h j=>h ⟨s.2,fun m c d b e f g i=>@j m c d b e f g i fun a k=>mG (mu k (b a).2)⟩,fun h j=>h fun m c d b {e f g i} _=>j.2 m c d b e f g i⟩
def gp{X:mP}{n:ℕ}(s:au X n)(a:s∈(aw X).obj (op ⦋n⦌))(b:¬aW s (n+1)):Fin (n+1):=lZ (ez s a b)
def hP{X:mP}{n:ℕ}(s:au X n)(a:s∈(aw X).obj (op ⦋n⦌))(b:¬aW s (n+1)):Fin (n+1):=lZ (k8 (ez s a b))
def bY{X:mP}{n:ℕ}(s:au X n)(a:s∈(aw X).obj (op ⦋n⦌))(b:¬aW s (n+1)):Fin (n+1):=lZ (k8 (k8 (ez s a b)))
lemma cR{X:mP}{n:ℕ}(s:au X n)(a:s∈(aw X).obj (op ⦋n⦌))(b:¬aW s (n+1)):gp s a b<hP s a b∧(hP s a b).1+1≤(bY s a b).1∧(∀i,s.ab i=true↔gp s a b≤ i∧i≤hP s a b)∧aW s (bY s a b).1∧¬aW s ((bY s a b).1+1):=k8 (k8 (k8 (ez s a b)))
lemma jG{X:mP}{n:ℕ}(s:au X n)(a:s∈(aw X).obj (op ⦋n⦌))(d:¬aW s (n+1)){j:ℕ}(e:aW s j):j≤(bY s a d).1:=by
 by_contra c
 exact(cR s a d).2.2.2.2 fun m w9 w6 b {p1 p2 q1 q2} h=>@e m w9 w6 b p1 p2 q1 q2 fun x f=>h x (by omega)
lemma js{X:mP}{n:ℕ}(s:au X n)(a:s∈(aw X).obj (op ⦋n⦌))(d:¬aW s (n+1)){j:ℕ}(e:aW s j)(f:¬aW s (j+1)):(bY s a d).1=j:=mD (by
  by_contra c;exact f fun m w9 w6 b {p1 p2 q1 q2} h=>@(cR s a d).2.2.2.1 m w9 w6 b p1 p2 q1 q2 fun x g=>h x (by omega))
  (jG s a d e)
def iU{m h c:ℕ}(p:Fin (c+1))(d:ℕ)(φ:Fin (m+1) →o Fin (c+1))(ψ:Fin (m+1) →o Fin (h+1))(i:∀a,p≤φ a):Fin (m+1) →o Fin (c+1):=⟨fun a=>if(ψ a).1≤d then p else φ a,fun a b g=>by
  have:(ψ a).1≤(ψ b).1:=ψ.monotone g;dsimp only;by_cases e:(ψ a).1≤d<;>by_cases f:(ψ b).1≤d
  · simp[e,f]
  · rw[zM e,zN f];exact i b
  · omega
  · rw[zN e,zN f];exact φ.monotone g⟩
lemma iS{m d b:ℕ}(p:Fin (b+1))(c:ℕ)(φ:Fin (m+1) →o Fin (b+1))(ψ:Fin (m+1) →o Fin (d+1))(e:∀a,p≤φ a)(a:Fin (m+1)):iU p c φ ψ e a=if(ψ a).1≤c then p else φ a:=rfl
def er{X:mP}{n:ℕ}(s:au X n)(d:s∈(aw X).obj (op ⦋n⦌))(e:¬aW s (n+1)):Prop:=∃hgap:(hP s d e).1+1<(bY s d e).1,∀(m:ℕ) (i f:Fin (m+1) →o Fin (n+1)) h₁ h₂,s.ag m i f h₁ h₂=s.ag m
   (iU (gp s d e) ((bY s d e).1-1) i f fun a=>(((cR s d e).2.2.1 (i a)).mp (av s (h₁ a a))).1)
   (bQ ((bY s d e).1-1) (by have:=(bY s d e).2;omega) f)
   (fun a b=>by
    obtain⟨h,_,g,_,_⟩:=cR s d e;have k:=(g _).mpr ⟨mU _,mS h⟩;exact d _ _ (by rw[iS];split_ifs;exact k;exact av s (h₁ a a))
     (by rw[iS];split_ifs;exact k;exact av s (h₁ b b)))
   (fun a=>by
    obtain⟨h,p,g,_,_⟩:=cR s d e;have l:(hP s d e).1<(f a).1:=bT s (d _ _ (av s (h₁ a a)) ((g _).mpr ⟨mS h,mU _⟩)) (h₂ a).1 (h₂ a).2
    have j:(hP s d e).1< (bQ ((bY s d e).1-1) (by have:=(bY s d e).2;omega) f a).1:=by{rw[f7];have:(bY s d e).1<n+1:=(bY s d e).2;have:=(f a).2;split_ifs <;>(try dsimp)<;>omega}
    exact⟨by
     change(if _ then _ else _)≤_;split_ifs
     · exact mc (mS (zI (Fin.lt_def.mp h) j))
     · exact mc (by rw[f7,zN (by omega)];exact(h₂ a).1),k9 fun c=>mu
      (((g _).mp (av s ((s.ad _ _).trans c))).2) j⟩)
def eX{X:mP}{n:ℕ}(u:au X n)(s:u∈(aw X).obj (op ⦋n⦌))(p b j:Fin (n+1))(h:p<b)(f:∀i,u.ab i=true↔p≤ i∧i≤b):au X (n+1):=
 let σ:Fin (n+2) →o Fin (n+1):=(j7 (lG j));have t:u.ab p=true:=(f p).mpr ⟨mU _,mS h⟩
 {ab:=fun i=>u.ab (σ i)
  aa:=fun i k=>u.aa (σ i) (σ k)
  ac:=fun i=>u.ac (σ i)
  ad:=fun i k=>u.ad (σ i) (σ k)
  ae:=fun i k l=>u.ae (σ i) (σ k) (σ l)
  af:=fun _ _ _ a c=>u.af _ _ _ (σ.monotone a) (σ.monotone c)
  ag:=fun m q e d g=>u.ag m
   (iU p j.1 (σ.comp q) e fun a=>((f _).mp (av u (d a a))).1)
   (σ.comp e)
   (fun a c=>s _ _
    (by change u.ab (if _ then _ else _)=true;split_ifs;exact t;exact av u (d a a))
    (by change u.ab (if _ then _ else _)=true;split_ifs;exact t;exact av u (d c c)))
   (fun a=>by
    have r:b<σ (e a):=bT u (s _ b (av u (d a a)) ((f b).mpr ⟨mS h,mU _⟩)) (σ.monotone (g a).1) (g a).2
    exact⟨by
     change(if _ then _ else _)≤_;split_ifs;exact mS (zI h r);exact σ.monotone (g a).1,k9 fun c=>mu
     (((f _).mp (av u ((u.ad _ _).trans c))).2) r⟩)
  aj:=fun v w x q e d _=>(d4 u rfl rfl).trans (u.aj v w x (iU p j.1 (σ.comp q) e fun a=>((f _).mp (av u (d a a))).1) (σ.comp e) _ _)}
def c9{X:mP}{n:ℕ}(u:au X n)(a:u∈(aw X).obj (op ⦋n⦌))(b:¬aW u (n+1)):au X (n+1):=eX u a (gp u a b) (hP u a b) (bY u a b)
  (cR u a b).1 (cR u a b).2.2.1
lemma fE{X:mP}{n:ℕ}(u:au X n)(a:u∈(aw X).obj (op ⦋n⦌))(d:¬aW u (n+1)):c9 u a d∈(aw X).obj (op ⦋n+1⦌):=by intro i k b c;exact a _ _ b c
lemma bn{X:mP}{n:ℕ}(u:au X n)(h:u∈(aw X).obj (op ⦋n⦌))(k:¬aW u (n+1)):(aq X).δ (bY u h k).castSucc (c9 u h k)=u:=by
 let j:=bY u h k;have e:∀a:Fin (n+1),(j7 (lG j)) (j.castSucc.succAbove a)=a:=fun a=>mR (fun f:⦋n⦌⟶⦋n⦌=>j7 f a) (kB (i:=j));refine bb (y0 fun a=>by dsimp[aq,c9,eX];exact mR u.ab (e a))
  (y0 fun a=>y0 fun c=>by dsimp[aq,c9,eX];exact zQ u.aa (e a) (e c))
  fun m d l t q=>by
   let g:Fin (m+1) →o Fin (n+1):=(j9 (lG j)) ((j9 (lF j.castSucc)) l);have p:∀a,g a=l a:=fun a=>e (l a)
   have r:∀a b,u.aa (d a) (d b)=true:=fun a b=>by{have:=t a b;change u.aa ((j7 (lG j)) (j.castSucc.succAbove (d a))) ((j7 (lG j)) (j.castSucc.succAbove (d b)))=true at this;rwa[e (d a),e (d b)] at this}
   have s:∀a,d a≤g a∧u.aa (d a) (g a)=false:=fun a=>⟨(p a).symm▸(q a).1,by
    have:=(q a).2;change u.aa ((j7 (lG j)) (j.castSucc.succAbove (d a))) (g a)=false at this;rwa[e (d a)] at this⟩
   refine(@(cR u h k).2.2.2.1 m _ d g _ r _ s fun a v=>?_).trans (d4 u rfl (ka (p)))
   change(if(j.castSucc.succAbove (l a)).1≤j.1 then _ else _)=_;rw[zN (by rw[p a] at v;rw[aE];simp only[val_castSucc];split_ifs<;>omega)];exact e (d a)
lemma dH{X:mP}{n:ℕ}(u:au X n)(d:u∈(aw X).obj (op ⦋n⦌))(c:¬aW u (n+1)):¬aW (c9 u d c) (n+2):=fun j=>c fun m φ₁ φ₂ ψ {x9 xA xB xC} _=>by
  have f:=bn u d c;have g:∀(h:Fin (m+1) →o Fin (n+1)) a b,u.ag m h ψ a b=((aq X).δ (bY u d c).castSucc (c9 u d c)).ag m h ψ (by rwa[f]) (by rwa[f]):=fun _ _ _=>by congr 1;exact f.symm
  have e:∀x y,(c9 u d c).aa ((bY u d c).castSucc.succAbove x) ((bY u d c).castSucc.succAbove y)=u.aa x y:=fun x y=>by show((aq X).δ (bY u d c).castSucc (c9 u d c)).aa x y=_;rw[f]
  rw[g φ₁,g φ₂];exact @j m _ _ _ (fun x y=>(e _ _).trans (x9 x y)) (fun x y=>(e _ _).trans (xA x y)) (fun a=>⟨(kS _).monotone (xB a).1,(e _ _).trans (xB a).2⟩) (fun a=>⟨(kS _).monotone (xC a).1,(e _ _).trans (xC a).2⟩) fun a i=>mG (mu i (((bY u d c).castSucc.succAbove (ψ a)).2))
lemma fB{X:mP}{n:ℕ}(u:au X n)(b:u∈(aw X).obj (op ⦋n⦌))(c:¬aW u (n+1)):aW (c9 u b c) ((bY u b c).1+1):=fun m φ₁ φ₂ ψ {_ _ _ _} xK=>d4 u (ka (fun a=>by
  change(if(ψ a).1≤(bY u b c).1 then gp u b c else (j7 (lG (bY u b c))) (φ₁ a))=(if(ψ a).1≤(bY u b c).1 then gp u b c else (j7 (lG (bY u b c))) (φ₂ a))
  by_cases g:(ψ a).1≤(bY u b c).1
  · rw[zM g,zM g]
  · rw[zN g,zN g];exact mR _ (xK a (by omega)))) rfl
lemma fY{X:mP}{n:ℕ}(u:au X n)(c:u∈(aw X).obj (op ⦋n⦌))(d:¬aW u (n+1)):let w:=c9 u c d;let f:=fE u c d;let e:=dH u c d
 gp w f e=(gp u c d).castSucc∧hP w f e=(hP u c d).castSucc∧bY w f e=(bY u c d).succ:=by
 obtain⟨s,B,v,_,A⟩:=cR u c d;let w:=c9 u c d;let f:=fE u c d;let e:=dH u c d;obtain⟨t,_,g,_,_⟩:=cR w f e;let j:=bY u c d;have l:∀i:Fin (n+2),w.ab i=true↔(gp u c d).1≤ i.1∧i.1≤(hP u c d).1:=fun i=>by{dsimp[w,c9,eX,SimplexCategory.σ];rw[v];change(gp u c d).1≤(j.predAbove i).1∧(j.predAbove i).1≤(hP u c d).1↔_;rw[aD];split_ifs<;>constructor<;>intro⟨a,b⟩<;>omega}
 refine⟨mD (((g _).mp ((l _).mpr ⟨mU _,mS s⟩)).1)
  (((l _).mp ((g _).mpr ⟨mU _,mS t⟩)).1),mD (((l _).mp ((g _).mpr ⟨mS t,mU _⟩)).2)
   (((g _).mp ((l _).mpr ⟨mS s,mU _⟩)).2),mT (js w f e (fB u c d) fun z=>A fun m w9 w6 b {p1 p2 q1 q2} h=>by
   have p:=bn u c d;have r:∀(a:Fin (m+1) →o Fin (n+1)) x y,u.ag m a b x y=((aq X).δ j.castSucc w).ag m a b (by rwa[p]) (by rwa[p]):=fun _ _ _=>by congr 1;exact p.symm
   have k:∀x y,w.aa (j.castSucc.succAbove x) (j.castSucc.succAbove y)=u.aa x y:=fun x y=>by change((aq X).δ j.castSucc w).aa x y=_;rw[bn]
   rw[r w9,r w6];exact @z m _ _ _ (fun x y=>(k _ _).trans (p1 x y)) (fun x y=>(k _ _).trans (p2 x y)) (fun x=>⟨(kS _).monotone (q1 x).1,(k _ _).trans (q1 x).2⟩) (fun x=>⟨(kS _).monotone (q2 x).1,(k _ _).trans (q2 x).2⟩) fun x q=>mR j.castSucc.succAbove
    (h x (by
     change j.1+2≤(j.castSucc.succAbove (b x)).1 at q;rw[aE] at q;split_ifs at q<;>omega)))⟩
lemma iz{X:mP}{n:ℕ}(u:au X n)(b:u∈(aw X).obj (op ⦋n⦌))(c:¬aW u (n+1)):er (c9 u b c) (fE u b c) (dH u b c):=by
 obtain⟨q,y,p⟩:=fY u b c;obtain⟨w,B,_,_,_⟩:=cR u b c;have:(gp u b c).1<(hP u b c).1:=w;let j:=bY u b c;refine⟨by rw[y,p];change(hP u b c).1+1<j.1+1;omega,fun m A d _ _=>?_⟩
 have f:(bY _ (fE u b c) (dH u b c)).1=j.1+1:=mR Fin.val p;refine d4 u (ka (fun a=>mT ?_)) (ka (fun a=>mT ?_))
 · have i:(j.predAbove (gp u b c).castSucc).1=(gp u b c).1:=by
    rw[aD];simp only[val_castSucc];rw[zM (by omega)]
   have l:∀{v h:ℕ} (r:Fin (h+1)) (k:ℕ) (s:Fin (m+1) →o Fin (h+1)) (t:Fin (m+1) →o Fin (v+1)) x,(iU r k s t x a).1=if(t a).1≤k then r.1 else (s a).1:=fun _ _ _ _ _=>by rw[iS];split_ifs<;>rfl
   refine(l _ _ _ _ _).trans ((?_:_=_).trans (l _ _ _ _ _).symm)
   rw[c4,f];simp only[Nat.add_sub_cancel];by_cases g:(d a).1=j.1
   · rw[g,zM (mU _),zM rfl,zN (by omega)];refine((mR (fun z=>(j.predAbove z).1) (iS _ _ _ _ _ a)).trans ?_).symm
     dsimp only[j] at g f q i ⊢ ;split_ifs with C
     · exact(mR (fun z=>((bY u b c).predAbove z).1) q).trans i
     · omega
   · rw[zN g];by_cases e:(d a).1≤j.1
     · rw[zM e,zM e]
     · rw[zN e,zN e];exact(mR (fun z=>((j7 (lG j)) z).1) ((iS _ _ A d _ a).trans (zN e))).symm
 · change(j.predAbove (d a)).1=(j.predAbove (bQ _ _ d a)).1;rw[aD,aD,c4,f];have:=(d a).2;have:=j.2;split_ifs<;>omega
lemma gy{X:mP}{n:ℕ}(u:au X n)(b:u∈(aw X).obj (op ⦋n⦌))(c:¬aW u (n+1))(r:Fin (n+2))(e:(bY u b c).1+1≤r.1):aW ((aq X).δ r (c9 u b c)) ((bY u b c).1+1):=fun m φ₁ φ₂ ψ {p1 p2 q1 q2} xK=>@fB X n u b c m
  ((j9 (lF r)) φ₁) ((j9 (lF r)) φ₂)
  ((j9 (lF r)) ψ) p1 p2 (fun a=>⟨(kS r).monotone (q1 a).1,(q1 a).2⟩) (fun a=>⟨(kS r).monotone (q2 a).1,(q2 a).2⟩) fun a d=>mR r.succAbove (xK a (by
   change _≤(r.succAbove (ψ a)).1 at d;rw[aE] at d;split_ifs at d<;>omega))
lemma ip{X:mP}{n:ℕ}(u:au X n)(b:u∈(aw X).obj (op ⦋n⦌))(d:¬aW u (n+1))(B:u∈(aq X).nonDegenerate n)(F:¬er u b d):c9 u b d∈(aq X).nonDegenerate (n+1):=by
 let j:=bY u b d;let w:=c9 u b d;obtain⟨G,L,l,_,J⟩:=cR u b d;intro x;rcases((aq X).mem_degenerate_iff _).mp x with⟨m,hm,α,_,τ,xF⟩;obtain⟨r,k⟩:=fr (by omega) α
 by_cases D:r=j
 · subst r;have i:u=(aq X).δ j.succ w:=kk (bn u b d) (fW w α τ xF j k);have t:=gy u b d j.succ (mU _);rw[<-i] at t;exact J t
 · by_cases h:r.succ=j.castSucc
   · have K:r.1+1=j.1:=mR Fin.val h;have y:(hP u b d).1+1<j.1:=by
      by_contra c
      have E:w.ab r.castSucc=w.ab r.succ:=by{have z:(aq X).map α.op τ=w:=xF;rw[<-z];exact mR τ.ab k}
      have H:w.ab r.castSucc=true:=by{dsimp[w,c9,eX,SimplexCategory.σ];rw[l];have C:=aD j r.castSucc;have:(gp u b d).1<(hP u b d).1:=G;change(gp u b d).1≤(j.predAbove r.castSucc).1∧(j.predAbove r.castSucc).1≤(hP u b d).1;rw[C];simp only[val_castSucc] at* ;split_ifs<;>omega}
      have I:w.ab r.succ=false:=k9 fun o=>by{rw[h] at o;dsimp[w,c9,eX,SimplexCategory.σ] at o;have:(j.predAbove j.castSucc).1≤(hP u b d).1:=((l _).mp o).2;rw[aD] at this;simp only[val_castSucc,le_refl, ↓reduceIte] at this;omega}
      exact l3 (kk H (E.trans I))
     have i:u=(aq X).δ r.castSucc w:=kk (bn u b d) (h▸(fW w α τ xF r k).symm);refine F ⟨y,fun q f e s A=>?_⟩
     have p:∀a:Fin (n+1),(j7 (lG j)) (r.castSucc.succAbove a)=if a.1=j.1-1 then ⟨j.1-1+1,by
      omega⟩ else a:=fun a=>mT (by
      change(j.predAbove (r.castSucc.succAbove a)).1=_;rw[aD,aE];have:=a.2;have:=r.2;have:=j.2;simp only[val_castSucc] at* ;split_ifs <;>(try dsimp)<;>omega)
     refine(show u.ag q f e s A=((aq X).δ r.castSucc w).ag q f e (by rwa[<-i]) (by rwa[<-i]) by congr 1).trans ?_
     refine d4 u (ka (fun a=>?_)) (ka (fun a=>?_))
     · change(if(r.castSucc.succAbove (e a)).1≤j.1 then gp u b d else (j7 (lG j)) (r.castSucc.succAbove (f a)))=(if(e a).1≤j.1-1 then gp u b d else f a);have v:(r.castSucc.succAbove (e a)).1≤j.1↔(e a).1≤j.1-1:=by{rw[aE];simp only[val_castSucc];split_ifs<;>omega}
       by_cases g:(e a).1≤j.1-1
       · rw[zM (v.mpr g),zM g]
       · rw[zN (fun c=>g (v.mp c)),zN g];refine(p (f a)).trans (zN fun c=>?_)
         have:(f a).1≤(hP u b d).1:=((l _).mp (av u (s a a))).2;omega
     · exact(p (e a)).trans (by change _=if _ then _ else _;rfl)
   · exact fd w j r D h α τ xF k (by rw[bn];exact B)
lemma bc{X:mP}{n m:ℕ}(s:au X n){a c b d:Fin (m+1) →o Fin (n+1)}{wA wQ wP wR}(e:a=b)(f:c=d):s.ag m a c wA wQ=s.ag m b d wP wR:=by subst e;subst f;rfl
lemma il{X:mP}{n:ℕ}(w:au X n)(j:w∈(aw X).obj (op ⦋n⦌))(z:¬aW w (n+1))(bs:w∈(aq X).nonDegenerate n)(cA:er w j z):∃(d:ℕ) (hd:n=d+1) (u:au X d) (p:u∈(aw X).obj (op ⦋d⦌)) (v:¬aW u (d+1)),u∈(aq X).nonDegenerate d∧¬er u p v∧c9 u p v=hd▸w:=by
 obtain⟨b3,cd⟩:=cA;obtain⟨b0,_,O,s4,s5⟩:=cR w j z;have:(gp w j z).1<(hP w j z).1:=b0;rcases n with _|d; · omega
 let k0:Fin (d+1):=⟨(bY w j z).1-1,by omega⟩;have a0:k0.1=(bY w j z).1-1:=rfl;let u:au X d:=(aq X).δ k0.castSucc w;let p:u∈(aw X).obj (op ⦋d⦌):=(aw X).map (lF k0.castSucc).op j;let p':Fin (d+1):=⟨(gp w j z).1,by omega⟩;let b':Fin (d+1):=⟨(hP w j z).1,by omega⟩
 have B:∀i:Fin (d+1),u.ab i=true↔p'≤ i∧i≤b':=fun i=>(O _).trans (by
  change(gp w j z).1≤(k0.castSucc.succAbove i).1∧(k0.castSucc.succAbove i).1≤(hP w j z).1↔(gp w j z).1≤ i.1∧i.1≤(hP w j z).1;rw[aE];have:(hP w j z).1+1<(bY w j z).1:=b3;have:(bY w j z).1<d+2:=(bY w j z).2;have:k0.castSucc.1=(bY w j z).1-1:=rfl;have:i.1<d+1:=i.2;split_ifs<;>omega)
 have Q:∀i:Fin (d+2),(hP w j z).1< i.1->w.ab i=false:=fun i T=>k9 fun c=>mu ((O i).mp c).2 T;have Z:=Q k0.castSucc (by change _<k0.1;omega);have M:=Q k0.succ (by change _<k0.1+1;omega)
 have I:∀{i l},w.ab i=false∨w.ab l=false->w.aa i l=false:=fun h=>k9 fun c=>h.elim (fun e=>by cases kk (av w c) e)
  fun e=>by cases kk (av w ((w.ad _ _).trans c)) e
 have J:p'<b':=b0;have s:eX u p p' b' k0 J B=w:=bb (y0 fun i=>by show w.ab (k0.castSucc.succAbove ((j7 (lG k0)) i))=_;rw[cc];split_ifs with g;exacts[M.trans ((mT g:i=k0.castSucc)▸Z.symm),rfl])
  (y0 fun i=>y0 fun l=>by
   show w.aa (k0.castSucc.succAbove ((j7 (lG k0)) i)) (k0.castSucc.succAbove ((j7 (lG k0)) l))=_;rw[cc,cc]
   by_cases R:i.1=k0.1
   · rw[zM R,I (mX M),I (mX ((mT R:i=k0.castSucc)▸Z))]
   · by_cases gl:l.1=k0.1
     · rw[zN R,zM gl,I (mY M),I (mY ((mT gl:l=k0.castSucc)▸Z))]
     · rw[zN R,zN gl])
  fun q φ G cp _=>(d4 w (ka (fun a=>by
   change k0.castSucc.succAbove (if(G a).1≤k0.1 then p' else _)=if(G a).1≤_ then _ else _;rw[a0];split_ifs
   · exact kF _ _ (show p'.1<k0.1 by dsimp[p'];omega)
   · exact(cc k0 (φ a)).trans (zN fun c=>by
     have:w.aa (k0.castSucc.succAbove ((j7 (lG k0)) (φ a))) _=true:=cp a a;rw[cc,zM c,I (mX M)] at this;cases this)))
   (ka (fun a=>(cc k0 (G a)).trans (by
    rw[f7];split_ifs<;>first|exact mT (by change k0.1+1=_;omega)|rfl)))).trans (cd q φ G _ _).symm
 have ar:¬aW u (k0.1+1):=fun H=>s5 fun m w9 w6 b {E F q1 q2} xK=>by
  have a1:∀(a:Fin (m+1) →o Fin (d+2)) (pa:∀x y,w.aa (a x) (a y)=true) (L:∀x,a x≤b x∧w.aa (a x) (b x)=false) x,(if(b x).1≤k0.1 then p' else k0.predAbove (a x))≤k0.predAbove (b x)∧u.aa (if(b x).1≤k0.1 then p' else k0.predAbove (a x)) (k0.predAbove (b x))=false:=fun a pa L x=>by{rw[<-s] at pa L;have hg:b'<k0.predAbove (b x):=bT u (p _ b' (av u (pa x x)) ((B b').mpr ⟨mS J,z9⟩)) ((j8 (lG k0)) (L x).1) (L x).2;exact⟨by split_ifs;exacts[mS (zI J hg),(lG k0).toOrderHom.monotone (L x).1],k9 fun c=>mu ((B _).mp (av u ((u.ad _ _).trans c))).2 hg⟩}
  rw[cg s.symm w9 b,cg s.symm w6 b];refine @H m _ _ _ _ _ (a1 w9 E q1) (a1 w6 F q2) fun x hx=>?_
  change(if(b x).1≤k0.1 then p' else _)=if(b x).1≤k0.1 then p' else _;split_ifs; · rfl
  exact mR k0.predAbove (xK x (by change k0.1+1≤(k0.predAbove (b x)).1 at hx;rw[aD] at hx;split_ifs at hx<;>omega))
 have v:¬aW u (d+1):=fun H=>ar fun m w9 w6 b {E F q1 q2} h=>@H m w9 w6 b E F q1 q2 fun x _=>h x (by omega)
 have W:bY u p v=k0:=mT (js u p v (fun m C D G {E F q1 q2} xK=>@s4 m ((j9 (lF k0.castSucc)) C) ((j9 (lF k0.castSucc)) D) ((j9 (lF k0.castSucc)) G) E F (fun a=>⟨(kS _).monotone (q1 a).1,(q1 a).2⟩) (fun a=>⟨(kS _).monotone (q2 a).1,(q2 a).2⟩) fun a S=>mR k0.castSucc.succAbove (xK a (by change _≤(k0.castSucc.succAbove (G a)).1 at S;rw[aE] at S;simp only[val_castSucc] at S;split_ifs at S<;>omega))) ar);obtain⟨b1,_,P,_,_⟩:=cR u p v;have ck:gp u p v=p':=mD ((P p').mp ((B p').mpr ⟨z9,mS J⟩)).1 ((B _).mp ((P _).mpr ⟨z9,mS b1⟩)).1;have b2:hP u p v=b':=mD ((B _).mp ((P _).mpr ⟨mS b1,z9⟩)).2 ((P b').mp ((B b').mpr ⟨mS J,z9⟩)).2;refine⟨d,rfl,u,p,v,fun hd=>iZ k0 hd (fun d' e k' cs m α V bL r f _ cn _ ai Y=>?_),fun⟨a2,bd⟩=>?_,by dsimp[c9];convert s⟩
 · subst e;obtain rfl:k'=k0:=mT cs;have U:w.ab f.castSucc=w.ab f.succ:=by{rw[<-s];show u.ab _=u.ab _;have N:(aq X).map α.op V=u:=bL;rw[<-N];exact mR V.ab (ai _ _ (Y _ _ (mT (by rw[aD,aD];simp))))}
   refine fI w bs f U (fun h=>j _ _ h (kk U h)) fun q C D t A _ _ _ _ ak K=>?_
   rw[cg s.symm C t,cg s.symm D A];dsimp only[eX];have N:(aq X).map α.op V=u:=bL;rw[cg N.symm,cg N.symm];refine d4 V (ka (fun a=>ai _ _ ?_)) (ka (fun a=>ai _ _ (Y _ _ (K a))))
   have k:=mR Fin.val (K a);change(f.predAbove _).1=(f.predAbove _).1 at k;rw[aD,aD,cn] at k;have T:(t a).1≤k0.1↔(A a).1≤k0.1:=by split_ifs at k<;>omega
   change r.predAbove (if(t a).1≤k0.1 then p' else _)=r.predAbove (if(A a).1≤k0.1 then p' else _);by_cases g:(t a).1≤k0.1<;>[rw[zM g,zM (T.mp g)];(rw[zN g,zN (T.not.mp g)];exact Y _ _ (ak a))]
 · rw[b2,W] at a2;change b'.1+1<k0.1 at a2;let f:Fin (d+1):=⟨k0.1-1,by omega⟩;have H:=Q f.castSucc (by change b'.1<k0.1-1;omega);have U:=Q f.succ (by change b'.1<k0.1-1+1;omega);refine fI w bs f (H.trans U.symm) (fun c=>mW (kk H c) ly) fun q C D t A E F _ _ ak K=>?_
   rw[cg s.symm C t,cg s.symm D A];dsimp only[eX];refine(bd q _ _ _ _).trans ((d4 u (ka (fun a=>?_)) (ka (fun a=>mT ?_))).trans (bd q _ _ _ _).symm)
   · have fe:C a=D a:=mT (by
      have:=((O _).mp (av w (E a a))).2;have:=((O _).mp (av w (F a a))).2;have k:=mR Fin.val (ak a);change(f.predAbove _).1=(f.predAbove _).1 at k;rw[aD,aD] at k;dsimp[f,b'] at* ;split_ifs at k<;>omega)
     change(if(k0.predAbove (t a)).1≤_ then _ else if(t a).1≤k0.1 then p' else k0.predAbove (C a))=if(k0.predAbove (A a)).1≤_ then _ else if(A a).1≤k0.1 then p' else k0.predAbove (D a)
     rw[ck,W,fe];have k:=mR Fin.val (K a);change(f.predAbove _).1=(f.predAbove _).1 at k;rw[aD,aD] at k;have h1:=aD k0 (t a);have h2:=aD k0 (A a);dsimp[f] at k;split_ifs at k h1 h2 ⊢<;>first|rfl|omega
   · rw[c4,c4,mR Fin.val W];exact gN k0 rfl (by omega) (K a)
lemma bN{X:mP}(s:(cX X).N):¬aW s.simplex.1 (s.dim+1):=(bw s.simplex).mp s.notMem
def bX(X:mP):(cX X).PairingCore where
 ι:={s:(cX X).N // ¬er s.simplex.1 s.simplex.2 (bN s)}
 dim s:=s.1.dim
 simplex s:=⟨c9 s.1.simplex.1 s.1.simplex.2 (bN s.1),fE s.1.simplex.1 s.1.simplex.2 (bN s.1)⟩
 index s:=(bY s.1.simplex.1 s.1.simplex.2 (bN s.1)).castSucc
 nonDegenerate₁ s:=(kw _ _).mpr
  (ip _ _ _ ((kw _ _).mp s.1.nonDegenerate)
   s.2)
 nonDegenerate₂ s:=(kw _ _).mpr (by
  have g:(aq X).δ _ _=s.1.simplex.1:=bn s.1.simplex.1 s.1.simplex.2 (bN s.1);have k:=(kw _ _).mp s.1.nonDegenerate;change(aq X).δ _ _∈_;rwa[g])
 notMem₁ s:=(bw _).mpr (dH _ _ _)
 notMem₂ s:=(bw _).mpr (by
  have g:=bn s.1.simplex.1 s.1.simplex.2 (bN s.1);have k:=bN s.1;change ¬aW ((aq X).δ _ _) _;rwa[g])
 injective_type₁' {s t} h:=by
  rcases s with⟨s,hs⟩;rcases t with⟨t,ht⟩;obtain⟨ds,⟨us,hus⟩,hns,hms,rfl⟩:=s.mk_surjective;obtain⟨dt,⟨ut,hut⟩,hnt,xQ,rfl⟩:=t.mk_surjective;obtain rfl:ds=dt:=Nat.succ.inj (mR S.dim h);have b:=h9 h;clear h;rename' b=>h;have a:c9 us hus ((bw _).mp hms)=c9 ut hut ((bw _).mp xQ):=mR z6 h
  have l:bY us hus ((bw _).mp hms)=bY ut hut ((bw _).mp xQ):=l8 (by
   have e:=(fY us hus ((bw _).mp hms)).2.2;have j:=(fY ut hut ((bw _).mp xQ)).2.2;dsimp at e j;rw[<-e,<-j];congr 1)
  obtain rfl:us=ut:=by
   rw[<-bn us hus ((bw _).mp hms),<-bn ut hut ((bw _).mp xQ),l,a]
  rfl
 injective_type₂' {s t} h:=by
  rcases s with⟨s,_⟩;rcases t with⟨t,_⟩;obtain⟨ds,⟨us,_⟩,_,_,rfl⟩:=s.mk_surjective;obtain⟨dt,⟨ut,_⟩,_,_,rfl⟩:=t.mk_surjective;obtain rfl:ds=dt:=mR S.dim h;have b:=h9 h;clear h;rename' b=>h;have a:=mR z6 h;have f:us=ut:=kk (bn us _ _) (a.trans (bn ut _ _));subst f;rfl
 type₁_ne_type₂' s t h:=by
  rcases s with⟨s,_⟩;rcases t with⟨t,ht⟩;obtain⟨ds,⟨us,hus⟩,_,hms,rfl⟩:=s.mk_surjective;obtain⟨dt,⟨ut,_⟩,_,_,rfl⟩:=t.mk_surjective;obtain rfl:ds+1=dt:=mR S.dim h;have b:=h9 h;clear h;rename' b=>h;have a:=mR z6 h;have f:c9 us hus ((bw ⟨us,hus⟩).mp hms)=ut:=a.trans (bn ut _ _);clear a;rename' f=>a;have e:=iz us hus ((bw _).mp hms);subst a;exact ht e
 surjective' x:=by
  by_cases i:er x.simplex.1 x.simplex.2 (bN x)
  · obtain⟨n,⟨w,hw⟩,hnw,hmw,rfl⟩:=x.mk_surjective;have c:=(bw ⟨w,hw⟩).mp hmw;rcases n with _|d
    · exact mG (by have:_+1<(bY w hw c).1:=i.1;have:(bY w hw c).1<1:=(bY w hw c).2;omega)
    rcases il w hw c
     ((kw _ _).mp hnw) i with
     ⟨d',xN,u,hu,hun,xM,xO,hstd⟩
    obtain rfl:d=d':=Nat.succ.inj xN;exact⟨⟨Subcomplex.N.mk ⟨u,hu⟩
     ((kw _ _).mpr xM)
     ((bw _).mpr hun),xO⟩,mX (by rw[S.ext_iff'];exact⟨rfl,mw hstd.symm⟩)⟩
  · exact⟨⟨x,i⟩,mY (by rw[S.ext_iff'];exact⟨rfl,mw (bn _ _ _).symm⟩)⟩
lemma iw{X:mP}{d:ℕ}(u:au X d)(f:u∈(aw X).obj (op ⦋d⦌))(e:¬aW u (d+1))(r:Fin (d+2))(hr:r≠(bY u f e).castSucc)(hv:¬aW ((aq X).δ r (c9 u f e)) (d+1)):let v:=(aq X).δ r (c9 u f e);let k:=(aw X).map (lF r).op (fE u f e)
 aX v<aX u∨(aX v=aX u∧(bY u f e).1<(bY v k hv).1)∨er v k hv:=by
 let w:=c9 u f e;let l:=fE u f e;let hwn:=dH u f e;let j:=bY u f e;let v:=(aq X).δ r w;let k:=(aw X).map (lF r).op l;obtain⟨ar,a1,V,_,_⟩:=cR u f e;have:(gp u f e).1<(hP u f e).1:=ar;have O:aX w=aX u:=by
  have Q:=dw w j.castSucc;have Y:w.ab j.castSucc=false:=k9 fun c=>by{dsimp[w,c9,eX,SimplexCategory.σ] at c;have:(j.predAbove j.castSucc).1≤(hP u f e).1:=((V _).mp c).2;rw[aD] at this;simp only[val_castSucc,le_refl, ↓reduceIte] at this;omega}
  rw[bn,zN (by rw[Y];exact ly),Nat.add_zero] at Q;exact Q.symm
 by_cases J:w.ab r=true
 · left;have A:aX v+(if w.ab r=true then 1 else 0)=aX w:=dw w r;rw[zM J,O] at A;exact Nat.lt_of_succ_le (zA A)
 · have hc:aX v=aX u:=by
    have A:=dw w r;rwa[zN J,Nat.add_zero,O] at A
   by_cases G:aW v (j.1+1)
   · right;left;exact⟨hc,jG v k hv G⟩
   · right;right;have a0:r.1<j.1:=by{have:r.1≠j.1:=l6 hr;by_contra c;exact G (gy u f e r (by omega))}
     obtain⟨M,R,S⟩:=fY u f e;have I:r.1<(gp u f e).1∨(hP u f e).1<r.1:=by
      by_contra c;refine J (((cR w l hwn).2.2.1 r).mpr ?_)
      rw[M,R];simp only[Fin.le_def,val_castSucc];omega
     have U:aW v j.1:=fun m φ₁ φ₂ h {p1 p2 q1 q2} xK=>@fB X d u f e m ((j9 (lF r)) φ₁) ((j9 (lF r)) φ₂) ((j9 (lF r)) h) p1 p2 (fun a=>⟨(kS r).monotone (q1 a).1,(q1 a).2⟩) (fun a=>⟨(kS r).monotone (q2 a).1,(q2 a).2⟩) fun a L=>mR r.succAbove (xK a (by
      change j.1+1≤(r.succAbove (h a)).1 at L;rw[aE] at L;split_ifs at L<;>omega))
     have H:(bY v k hv).1=j.1:=js v k hv U G;obtain⟨P,_,t,_,_⟩:=cR v k hv;have p:∀i:Fin (d+1),v.ab i=true↔(if r.1<(gp u f e).1 then (gp u f e).1-1 else (gp u f e).1)≤ i.1∧i.1≤(if r.1<(gp u f e).1 then (hP u f e).1-1 else (hP u f e).1):=by
      intro i;change w.ab (r.succAbove i)=true↔_;rw[(cR w l hwn).2.2.1,M,R];change(gp u f e).1≤(r.succAbove i).1∧(r.succAbove i).1≤(hP u f e).1↔_;rw[aE];rcases I with _|_ <;>(split_ifs<;>constructor<;>intro⟨a,b⟩<;>omega)
     have ak:(gp v k hv).1=if r.1<(gp u f e).1 then (gp u f e).1-1 else (gp u f e).1:=by
      let F:Fin (d+1):=if g:r.1<(gp u f e).1 then ⟨(gp u f e).1-1,by have:=(gp u f e).2;omega⟩ else ⟨(gp u f e).1,by have:=j.2;omega⟩
      have o:F.1=if r.1<(gp u f e).1 then (gp u f e).1-1 else (gp u f e).1:=by dsimp[F];split_ifs<;>rfl
      rw[<-o];exact mD (((t F).mp ((p F).mpr ⟨by rw[o],by rw[o];split_ifs<;>omega⟩)).1)
       (by rw[o];exact((p _).mp ((t _).mpr ⟨mU _,mS P⟩)).1)
     have ai:(hP v k hv).1=if r.1<(gp u f e).1 then (hP u f e).1-1 else (hP u f e).1:=by
      let z:Fin (d+1):=if g:r.1<(gp u f e).1 then ⟨(hP u f e).1-1,by have:=(hP u f e).2;omega⟩ else ⟨(hP u f e).1,by have:=j.2;omega⟩
      have n:z.1=if r.1<(gp u f e).1 then (hP u f e).1-1 else (hP u f e).1:=by dsimp[z];split_ifs<;>rfl
      rw[<-n];exact mD (by rw[n];exact((p _).mp ((t _).mpr ⟨mS P,mU _⟩)).2)
       (((t z).mp ((p z).mpr ⟨by rw[n];split_ifs<;>omega,by rw[n]⟩)).2)
     refine⟨by rw[ai,H];rcases I with _|_ <;>(split_ifs<;>omega),fun q N h K B=>((iz u f e).2 q ((j9 (lF r)) N) ((j9 (lF r)) h) K (fun a=>⟨(kS r).monotone (B a).1,(B a).2⟩)).trans ?_⟩
     have W:∀(s:au X (d+1)) μ ν x y,((aq X).δ r s).ag q μ ν x y=s.ag q ((lF r).op.unop.toOrderHom.comp μ) ((lF r).op.unop.toOrderHom.comp ν) x (fun a=>⟨(kS r).monotone (y a).1,(y a).2⟩):=fun _ _ _ _ _=>rfl
     dsimp only[v];rw[W];exact d4 w (ka (fun a=>by
      change(if(r.succAbove (h a)).1≤(bY w l hwn).1-1 then gp w l hwn else r.succAbove (N a))=r.succAbove (if(h a).1≤(bY v k hv).1-1 then gp v k hv else N a)
      rw[S,H];simp only[val_succ,Nat.add_sub_cancel];have Z:r.succAbove (gp v k hv)=gp w l hwn:=mT (by
       rw[M,aE,ak];simp only[val_castSucc];rcases I with _|_ <;>(split_ifs<;>omega))
      rw[<-Z];have C:(r.succAbove (h a)).1≤j.1↔(h a).1≤j.1-1:=by
       rw[aE];split_ifs<;>omega
      by_cases g:(h a).1≤j.1-1
      · rw[zM (C.mpr g),zM g]
      · rw[zN (fun c=>g (C.mp c)),zN g])) (ka (fun a=>mT (by
      have T:∀(D E:ℕ) xR xS,D=j.1+1->E=j.1->(bQ (D-1) xR ((j9 (lF r)) h) a).1=(((lF r).op.unop.toOrderHom.comp (bQ (E-1) xS h)) a).1:=by
       rintro D E xR xS e1 e2;have K:=(c4 (D-1) xR ((j9 (lF r)) h) a).trans (by have C:=aE r (h a);change(if(r.succAbove (h a)).1=_ then _ else (r.succAbove (h a)).1)=_;rw[C,e1])
       have B:(((lF r).op.unop.toOrderHom.comp (bQ (E-1) xS h)) a).1=_:=(aE r _).trans (by rw[c4,e2])
       refine K.trans (zZ ?_ B.symm)
       have:=(h a).2;have:=r.2;have:=j.2;split_ifs<;>omega
      exact T _ _ _ _ (mR Fin.val S) H)))
instance(X:mP):(bX X).IsProper where
 isUniquelyCodimOneFace s:=(iff _ _).mpr ⟨(bX X).index s,rfl,fun r j=>by
  by_contra f
  have b:(aw X).toSSet.δ r ((bX X).simplex s)=(aw X).toSSet.δ ((bX X).index s) ((bX X).simplex s):=j;have a:(aq X).δ r (c9 s.1.simplex.1 s.1.simplex.2 (bN s.1))=s.1.simplex.1:=(mR z6 b).trans (bn _ _ _);rcases iw s.1.simplex.1 s.1.simplex.2 (bN s.1) r f
   (a.symm▸bN s.1) with c1|⟨_,c2⟩|c3
  · exact lt_irrefl _ (lt_of_eq_of_lt (mR aX a.symm) c1)
  · have d:∀(v:au X s.1.dim)(_:v=s.1.simplex.1) b h2,(bY v b h2).1=(bY s.1.simplex.1 s.1.simplex.2 (bN s.1)).1:=by
     rintro _ rfl _ _;rfl
    exact lt_irrefl _ (lt_of_lt_of_eq c2 (d _ a _ _))
  · have c:∀(v:au X s.1.dim)(e:v=s.1.simplex.1) (i:v∈(aw X).obj (op ⦋s.1.dim⦌)) (g:¬aW v (s.1.dim+1)),er v i g->False:=by
     rintro _ rfl _ _ h;exact s.2 h
    exact c _ a _ _ c3⟩
instance(X:mP):(bX X).IsInner where
 ne_zero s hc:=by
  obtain⟨a,b,_,_,_⟩:=cR s.1.simplex.1 s.1.simplex.2 (bN s.1);have:(bY s.1.simplex.1 s.1.simplex.2 (bN s.1)).1=0:=mR Fin.val hc;have:(gp _ _ _).1<(hP _ _ _).1:=a;omega
 ne_last s hc:=by have:(bY s.1.simplex.1 s.1.simplex.2 (bN s.1)).1=s.1.dim+1:=mR Fin.val hc;have:(bY s.1.simplex.1 s.1.simplex.2 (bN s.1)).1<s.1.dim+1:=(bY s.1.simplex.1 s.1.simplex.2 (bN s.1)).2;omega
def jr(X:mP):(bX X).WeakRankFunction ℕ where
 rank s:=aX s.1.simplex.1*(s.1.dim+2)+(s.1.dim+1- (bY s.1.simplex.1 s.1.simplex.2 (bN s.1)).1)
 lt {s t} hst xP:=by
  rcases hst with⟨xL,xJ⟩;obtain⟨f,l,e⟩:=N.le_iff_exists_mono.mp xJ.le;change s.1.dim=t.1.dim at xP;rcases s with⟨s1,xT⟩;rcases t with⟨t1,xU⟩;obtain⟨ds,⟨us,hus⟩,hns,hms,rfl⟩:=s1.mk_surjective;obtain⟨dt,⟨ut,hut⟩,hnt,xQ,rfl⟩:=t1.mk_surjective;obtain rfl:ds=dt:=xP;obtain⟨r,rfl⟩:=@eq_δ_of_mono ds f l;have b:¬aW ut (ds+1):=(bw ⟨ut,hut⟩).mp xQ;have a:¬aW us (ds+1):=(bw ⟨us,hus⟩).mp hms;have c:(aq X).δ r (c9 ut hut b)=us:=(mR z6 e).trans (bn us hus a)
  have g:r≠(bY ut hut b).castSucc:=fun k=>xL (by
   have:us=ut:=kk c (by rw[k];exact bn ut hut b)
   subst this;rfl)
  rcases iw ut hut b r g (c.symm▸a) with c1|⟨c1,c2⟩|c3
  · change aX ((aq X).δ r _)<_ at c1;rw[c] at c1
    have:(bY us hus a).1<ds+1:=(bY us hus a).2;have:(bY ut hut b).1<ds+1:=(bY ut hut b).2;have m:=Nat.mul_le_mul_right (ds+2) c1;rw[Nat.succ_mul] at m;change aX us*(ds+2)+(ds+1- (bY us hus a).1)<
     aX ut*(ds+2)+(ds+1- (bY ut hut b).1);omega
  · change aX ((aq X).δ r _)=_ at c1;rw[c] at c1;have j:∀(v:au X ds)(_:v=us) h1 h2,(bY v h1 h2).1=(bY us hus a).1:=by rintro _ rfl _ _;rfl
    have i:(bY ut hut b).1<(bY us hus a).1:=by{refine lt_of_lt_of_eq c2 (j _ c _ _)}
    clear c2;rename' i=>c2;have:(bY us hus a).1<ds+1:=(bY us hus a).2;change aX us*(ds+2)+(ds+1- (bY us hus a).1)<
     aX ut*(ds+2)+(ds+1- (bY ut hut b).1)
    rw[c1];omega
  · have d:∀(v:au X ds)(_:v=us) (o:v∈(aw X).obj (op ⦋ds⦌)) (n:¬aW v (ds+1)),er v o n->False:=by
     rintro _ rfl _ _ h;exact xT h
    exact mG (d _ c _ _ c3)
lemma ei(X:mP):kJ (aC X).ι:=by
 have:(bX X).IsRegular:=(jr X).isRegular;have a:kJ (cX X).ι:=(bX X).pairing.innerAnodyneExtensions;let e:(aC X:mP)≅(cX X:mP):=
  {hom:=
    {app:=fun _=>ml fun s=>⟨⟨s.1,s.2.1⟩,s.2⟩
     naturality:=fun _ _ _=>rfl}
   inv:=
    {app:=fun _=>ml fun s=>⟨s.1.1,s.2⟩
     naturality:=fun _ _ _=>rfl}
   hom_inv_id:=rfl
   inv_hom_id:=rfl}
 exact(show e.hom≫(cX X).ι≫(aw X).ι=(aC X).ι from rfl)▸ comp_mem kJ e.hom _ (by have:IsIso e.hom:=e.isIso_hom;exact of_isIso _ e.hom)
  (comp_mem kJ _ _ a (hO X))
def a6:MorphismProperty mP:=fun _ _ f=>Mono f∧∀(Q:mP)[Q.Quasicategory],aU ((pre f).app Q)
lemma ib{A B:mP}(f:A⟶B):a6 f↔Mono f∧∀(Q:mP)[Q.Quasicategory] (n:ℕ),zB (ks (zF) f (mO n).ι).ι (terminal.from Q):=by
 refine⟨fun⟨j,i⟩=>⟨j,fun Q _ n=>?_⟩,fun⟨j,i⟩=>⟨j,fun Q _ n=>?_⟩⟩
 · let d:=ks (zF) f (mO n).ι;let a:=Functor.PullbackObjObj.ofHasPullback internalHom f (terminal.from Q);have h:=i Q n;have:zB (mO n).ι a.π:=by
    let c:IsTerminal ((ihom B).obj ( ⊤_ mP)):=IsTerminal.ofUniqueHom (fun _=>curry (terminal.from _)) fun _ _=>aT (lW _ _);let k:IsTerminal ((ihom A).obj ( ⊤_ mP)):=IsTerminal.ofUniqueHom (fun _=>curry (terminal.from _)) fun _ _=>aT (lW _ _);let b:=(internalHom.obj (op A)).map (terminal.from Q);let g2:=(internalHom.map f.op).app ( ⊤_ mP);let g:((ihom A).obj Q)≅y3 b g2:=
     {hom:=pullback.lift (𝟙 _) (c.from _) (k.hom_ext _ _)
      inv:=mo b g2
      hom_inv_id:=lJ _ _ _
      inv_hom_id:=pullback.hom_ext (((ma _ _ _).trans ((mR _ (lJ _ _ _)).trans (lV _))).trans (lU _).symm) (c.hom_ext _ _)}
    let e:Arrow.mk ((pre f).app Q)≅Arrow.mk a.π:=Arrow.isoMk (Iso.refl _) g (pullback.hom_ext (((lU a.π=≫mo b g2).trans (lJ _ _ _)).trans ((ma _ _ _).trans ((mR _ (lJ _ _ _)).trans (lV _))).symm) (c.hom_ext _ _));exact(HasLiftingProperty.iff_of_arrow_iso_right (mO n).ι e).mp h
   exact(internalHomAdjunction₂.hasLiftingProperty_iff d a).mpr this
 · let d:=ks (zF) f (mO n).ι
   let a:=Functor.PullbackObjObj.ofHasPullback internalHom f (terminal.from Q);have h:=(internalHomAdjunction₂.hasLiftingProperty_iff d a).mp (i Q n);let c:IsTerminal ((ihom B).obj ( ⊤_ mP)):=IsTerminal.ofUniqueHom (fun _=>curry (terminal.from _)) fun _ _=>aT (lW _ _);let k:IsTerminal ((ihom A).obj ( ⊤_ mP)):=IsTerminal.ofUniqueHom (fun _=>curry (terminal.from _)) fun _ _=>aT (lW _ _);let b:=(internalHom.obj (op A)).map (terminal.from Q);let g2:=(internalHom.map f.op).app ( ⊤_ mP);let g:y3 b g2≅((ihom A).obj Q):=
    {hom:=mo b g2
     inv:=pullback.lift (𝟙 _) (c.from _) (k.hom_ext _ _)
     hom_inv_id:=pullback.hom_ext (((ma _ _ _).trans ((mR _ (lJ _ _ _)).trans (lV _))).trans (lU _).symm) (c.hom_ext _ _)
     inv_hom_id:=lJ _ _ _}
   let e:Arrow.mk a.π≅Arrow.mk ((pre f).app Q):=Arrow.isoMk (Iso.refl _) g ((lU ((pre f).app Q)).trans (lJ _ _ _).symm);exact(HasLiftingProperty.iff_of_arrow_iso_right (mO n).ι e).mp h
lemma cS{A B X Y:mP}{f:A⟶B}{t:A⟶X}{b:B⟶Y}{l:X⟶Y}[Mono f](a:mJ f t b l):Mono l:=by
 rw[kM];intro m;exact Types.pushoutCocone_inr_mono_of_isColimit (a.map ((evaluation _ _).obj m)).isColimit
lemma fQ{A B:mP}{f:A⟶B}(v:anodyneExtensions.{0} f):Mono f:=by
 rw[anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape] at v;rcases v with⟨X,Y,g,hr,⟨tc⟩⟩;have D:∀k:ℕ,Mono (tc.F.map (z8 (mC k))):=fun k=>by
  have K:=tc.map_mem k (fun R=>Nat.not_succ_le_self k (R (mC k)));have H:MorphismProperty.coproducts.{0} kY≤ monomorphisms mP:=by
   intro _ _ _ o;rw[MorphismProperty.coproducts_iff] at o;obtain⟨J,E⟩:=o;obtain⟨v8,v3,l,b,c,C,a,O⟩:=E;have:∀j,Mono (a.app j):=fun j=>by
    have I:∀{U V:mP}(w:U⟶V),kY w->Mono w:=by{intro _ _ _ z;simp only[modelCategoryQuillen.J,iSup_iff] at z;obtain⟨_,⟨_⟩⟩:=z;infer_instance}
    exact I _ (O j)
   rw[MorphismProperty.monomorphisms.iff,kM];intro m;rw[lx];intro x y d;let t:=ld ((evaluation _ _).obj m) c;let e:=ld ((evaluation _ _).obj m) C;obtain⟨⟨ix⟩,sx,rfl⟩:=kp t x;obtain⟨⟨iy⟩,sy,rfl⟩:=kp t y;have p:∀(i:J) s,(c.map b a).app m ((l.ι.app ⟨i⟩).app m s)=(b.ι.app ⟨i⟩).app m ((a.app ⟨i⟩).app m s):=fun i s=>(kd (c.ι_map b a ⟨i⟩) m) s;change(c.map b a).app m ((l.ι.app ⟨ix⟩).app m sx)=(c.map b a).app m ((l.ι.app ⟨iy⟩).app m sy) at d;rw[p,p] at d;let cf2:Cofan (fun j:J=>(v3.obj ⟨j⟩).obj m):=Cofan.mk (b.pt.obj m) fun j=>(b.ι.app ⟨j⟩).app m;let G:IsColimit cf2:=Cofan.IsColimit.mk cf2 (fun s=>e.desc ⟨s.pt,Discrete.natTrans fun⟨j⟩=>s.inj j⟩) (fun s j=>e.fac ⟨s.pt,Discrete.natTrans fun⟨k⟩=>s.inj k⟩ ⟨j⟩) (fun s u n=>e.hom_ext fun⟨j⟩=>(n j).trans (e.fac ⟨s.pt,Discrete.natTrans fun⟨k⟩=>s.inj k⟩ ⟨j⟩).symm);obtain⟨rfl,N⟩:=(Cofan.inj_apply_eq_iff_of_isColimit G ((a.app ⟨ix⟩).app m sx) ((a.app ⟨iy⟩).app m sy)).mp d;have:Mono ((a.app ⟨ix⟩).app m):=inferInstance;rw[((lx _).mp this) N]
  have M:(MorphismProperty.coproducts.{0} kY).pushouts≤ monomorphisms mP:=by{rintro _ _ _ ⟨_,_,u,_,_,n,hpo⟩;have:Mono u:=H u n;exact cS hpo.flip}
  exact M _ K
 have L:∀{i j:ℕ}(h:i≤j),Mono (tc.F.map (z8 h)):=by
  intro i j h;obtain⟨r,rfl⟩:=Nat.exists_eq_add_of_le h;induction r with
  | zero=>
   have:z8 h=𝟙 i:=lL _ _;rw[this,tc.F.map_id];infer_instance
  | succ r ih=>
   have:z8 h=z8 (le_add_right i r)≫z8 (mC (i+r)):=rfl;rw[this,tc.F.map_comp];have:=ih (le_add_right i r);have:=D (i+r);exact mono_comp _ _
 have S:Mono g:=by
  have:Mono (tc.incl.app (0:ℕ)):=by
   rw[kM];intro m;rw[lx];let P:=ld ((evaluation _ _).obj m) tc.isColimit;intro x y d;obtain⟨k,Q,q⟩:=(isColimit_eq_iff' P x y).mp d;have:Q=z8 (mz k):=lL _ _;rw[this] at q;have:Mono ((tc.F.map (z8 (mz k))).app m):=by have:=L (mz k);infer_instance
   exact((lx _).mp this) q
  rw[<-tc.fac];exact mono_comp _ _
 have:Mono (f≫hr.i.right):=by{rw[show f≫hr.i.right=hr.i.left≫g from hr.i.w.symm];have:Mono hr.i.left:=mono_of_mono_fac (show hr.i.left≫hr.r.left=𝟙 _ from mR CommaMorphism.left hr.retract);exact mono_comp _ _}
 exact mono_of_mono_fac (rfl:f≫hr.i.right=f≫hr.i.right)
lemma dX{A B:mP}{f:A⟶B}(a:kJ f):a6 f:=by
 have:Mono f:=fQ (SSet.innerAnodyneExtensions_le _ a);rw[ib];refine⟨this,fun Q _ n=>?_⟩
 have d:SSet.innerFibrations.{0} (terminal.from Q):=by
  intro _ _ _ b;simp only[SSet.innerHornInclusions_eq_iSup,iSup_iff] at b;obtain⟨m,⟨⟨i,hi0,hin⟩⟩⟩:=b;exact⟨fun{u _} _=>by
   obtain⟨l,c⟩:=kN hi0 hin u;exact⟨⟨l,c.symm,lW _ _⟩⟩⟩
 exact SSet.innerAnodyneExtensions_pushoutObjObjι' _ a _ d
lemma fy{A B:mP}(f:A⟶B)[IsIso f]:a6 f:=⟨inferInstance,fun Q _ n=>by
 have:IsIso ((pre f).app Q):=⟨⟨(pre (inv f)).app Q,by rw[<-lI,<-pre_map,IsIso.inv_hom_id,pre_id,NatTrans.id_app],by rw[<-lI,<-pre_map,IsIso.hom_inv_id,pre_id,NatTrans.id_app]⟩⟩
 infer_instance⟩
lemma d5{A B C:mP}{f:A⟶B}{g:B⟶C}(a:a6 f)(b:a6 g):a6 (f≫g):=by
 have:=a.1;have:=b.1;refine⟨mono_comp f g,fun Q _ n=>?_⟩
 rw[pre_map,lI];have:=a.2 Q n;have:=b.2 Q n;infer_instance
lemma eA{A B X Y:mP}{f:A⟶B}{t:A⟶X}{l:X⟶Y}{b:B⟶Y}(a:mJ f t b l)(e:a6 f):a6 l:=by
 have:=e.1;have:Mono l:=cS a;refine⟨this,fun Q _ n=>?_⟩
 have c:IsPullback ((pre b).app Q) ((pre l).app Q) ((pre f).app Q) ((pre t).app Q):=by
  refine⟨⟨by
   rw[<-lI,<-pre_map,a.w,pre_map,lI]⟩,⟨PullbackCone.IsLimit.mk _
   (fun s=>curry ((a.map (z7 s.pt)).desc
    (uncurry s.fst) (uncurry s.snd) (by
     have:=mR uncurry s.condition;rwa[uncurry_pre_app,uncurry_pre_app] at this)))
   (fun s=>aT (by
    rw[uncurry_pre_app,mm];exact(a.map (z7 s.pt)).inl_desc _ _ _))
   (fun s=>aT (by
    rw[uncurry_pre_app,mm];exact(a.map (z7 s.pt)).inr_desc _ _ _))
   (fun s m g h=>aT ((a.map (z7 s.pt)).hom_ext
    (by
     have i:(b▷s.pt)≫uncurry m=uncurry s.fst:=by{rw[<-g,uncurry_pre_app]}
     exact i.trans (by
      change _=(b▷s.pt)≫uncurry (curry _);rw[mm];exact((a.map (z7 s.pt)).inl_desc _ _ _).symm))
    (by
     have j:(l▷s.pt)≫uncurry m=uncurry s.snd:=by{rw[<-h,uncurry_pre_app]}
     exact j.trans (by
      change _=(l▷s.pt)≫uncurry (curry _);rw[mm];exact((a.map (z7 s.pt)).inr_desc _ _ _).symm))))⟩⟩
 exact⟨fun{u v} sq=>by
  have:=e.2 Q n;let d:CommSq (u≫(pre b).app Q) (mO n).ι ((pre f).app Q) (v≫(pre t).app Q):=⟨by rw[z1,c.w,sq.w_assoc]⟩
  refine⟨⟨c.lift d.lift v d.fac_right,c.hom_ext (by rw[z1,c.lift_fst,d.fac_left])
   (by rw[z1,c.lift_snd,sq.w]),c.lift_snd _ _ _⟩⟩⟩
lemma hI{ι:Type}{A B:ι->mP}(f:∀i,A i⟶B i)(l:∀i,a6 (f i)):a6 (lX f):=by
 have r:∀i,Mono (f i):=fun i=>(l i).1
 have m:Mono (lX f):=by
  rw[kM];intro n;rw[lx];let h:=isColimitCofanMkObjOfIsColimit ((evaluation _ _).obj n) A _ (coproductIsCoproduct A);let p:=isColimitCofanMkObjOfIsColimit ((evaluation _ _).obj n) B _ (coproductIsCoproduct B);intro x y c;obtain⟨⟨ix⟩,sx,rfl⟩:=kp h x;obtain⟨⟨iy⟩,sy,rfl⟩:=kp h y;have g:∀i (s:(A i).obj n),(lX f).app n ((me A i).app n s)=(me B i).app n ((f i).app n s):=fun i s=>(kd ((show me A i≫lX f=f i≫me B i by simp)) n) s
  change(lX f).app n ((me A ix).app n sx)=(lX f).app n ((me A iy).app n sy) at c;rw[g,g] at c;obtain⟨rfl,e⟩:=(Cofan.inj_apply_eq_iff_of_isColimit p _ _).mp c;dsimp at e;have o:Injective ((f ix).app n):=by
   rw[<-lx];infer_instance
  rw[o e]
 refine⟨m,fun Q _ k=>⟨fun{u v} sq=>?_⟩⟩
 have a:∀i,∃li:Δ[k]⟶(ihom (B i)).obj Q,(mO k).ι≫li=u≫(pre (me B i)).app Q∧li≫(pre (f i)).app Q=v≫(pre (me A i)).app Q:=fun i=>by{have:=(l i).2 Q k;let d:CommSq (u≫(pre (me B i)).app Q) (mO k).ι ((pre (f i)).app Q) (v≫(pre (me A i)).app Q):=⟨by rw[z1,<-lI,<-pre_map,<-(show me A i≫lX f=f i≫me B i by simp),pre_map,lI,<-z1,sq.w,z1]⟩;exact⟨d.lift,d.fac_left,d.fac_right⟩}
 let q:=ld (z7 Δ[k]) (coproductIsCoproduct B);let L:( ∐ B)⊗Δ[k]⟶Q:=Cofan.IsColimit.desc (isColimitCofanMkObjOfIsColimit (z7 Δ[k]) B _ (coproductIsCoproduct B)) fun i=>uncurry (lZ (a i));refine⟨⟨curry L,aT ?_,aT ?_⟩⟩
 · rw[lj,mm];refine(ld (z7 (mO k:mP)) (coproductIsCoproduct B)).hom_ext fun⟨i⟩=>?_
   change(me B i▷(mO k:mP))≫_=(me B i▷(mO k:mP))≫_;have b:(me B i▷Δ[k])≫L=uncurry (lZ (a i)):=(isColimitCofanMkObjOfIsColimit (z7 Δ[k]) B _ (coproductIsCoproduct B)).fac (Cofan.mk Q fun j=>uncurry (lZ (a j))) ⟨i⟩;rw[<-z1,<-whisker_exchange,z1,b];change _=_;rw[<-lj,(k8 (a i)).1,uncurry_pre_app]
 · rw[uncurry_pre_app,mm];refine(ld (z7 Δ[k]) (coproductIsCoproduct A)).hom_ext fun⟨i⟩=>?_
   change(me A i▷Δ[k])≫_=(me A i▷Δ[k])≫_;have b:(me B i▷Δ[k])≫L=uncurry (lZ (a i)):=(isColimitCofanMkObjOfIsColimit (z7 Δ[k]) B _ (coproductIsCoproduct B)).fac (Cofan.mk Q fun j=>uncurry (lZ (a j))) ⟨i⟩;rw[<-z1,<-comp_whiskerRight,(show me A i≫lX f=f i≫me B i by simp),comp_whiskerRight,z1,b];change _=_;rw[<-uncurry_pre_app,(k8 (a i)).2,uncurry_pre_app]
lemma ie{A B X Y:mP}{f:A⟶B}{g:X⟶Y}(a:RetractArrow f g)(b:a6 g):a6 f:=by
 have:=b.1;have d:Mono f:=(monomorphisms mP).of_retract a b.1;refine⟨d,fun Q _ n=>?_⟩
 have c:RetractArrow ((pre f).app Q) ((pre g).app Q):=
  {i:=Arrow.homMk ((pre a.r.right).app Q)
    ((pre a.r.left).app Q) (by
     dsimp;rw[<-lI,<-lI,<-pre_map,<-pre_map];exact mR (fun h=>(pre h).app Q) a.r.w.symm)
   r:=Arrow.homMk ((pre a.i.right).app Q)
    ((pre a.i.left).app Q) (by
     dsimp;rw[<-lI,<-lI,<-pre_map,<-pre_map];exact mR (fun h=>(pre h).app Q) a.i.w.symm)
   retract:=CommaMorphism.ext
    (by
     change(pre a.r.right).app Q≫(pre a.i.right).app Q=𝟙 _;rw[<-lI,<-pre_map,show a.i.right≫a.r.right=𝟙 _ from mR CommaMorphism.right a.retract,pre_id,NatTrans.id_app])
    (by
     change(pre a.r.left).app Q≫(pre a.i.left).app Q=𝟙 _;rw[<-lI,<-pre_map,show a.i.left≫a.r.left=𝟙 _ from mR CommaMorphism.left a.retract,pre_id,NatTrans.id_app])}
 have:=b.2 Q n;exact((MorphismProperty.ofHoms fun _:Unit=>(mO n).ι).rlp.of_retract c fun _ _ _ ⟨_⟩=>inferInstance) _ ⟨()⟩
lemma f6{A B:mP}{f:A⟶B}(tc:a6.TransfiniteCompositionOfShape ℕ f):a6 f:=by
 have e:∀k:ℕ,a6 (tc.F.map (z8 (mC k))):=fun k=>tc.map_mem k (not_isMax k)
 have q:∀{i j:ℕ}(h:i≤j),Mono (tc.F.map (z8 h)):=by
  intro i j h;obtain⟨d,rfl⟩:=Nat.exists_eq_add_of_le h;induction d with
  | zero=>rw[show z8 h=𝟙 i from lL _ _,tc.F.map_id];infer_instance
  | succ d ih=>
   rw[show z8 (le_add_right i (d+1))=z8 (le_add_right i d)≫z8 (mC (i+d)) from rfl,tc.F.map_comp];have:=(e (i+d)).1;have:=ih (le_add_right i d);exact mono_comp _ _
 have C:Mono f:=by
  have E:Mono (tc.incl.app (0:ℕ)):=by
   rw[kM];intro n;rw[lx];let t:=ld ((evaluation _ _).obj n) tc.isColimit;intro x y s;obtain⟨k,z,l⟩:=(isColimit_eq_iff' t x y).mp s;have:z=z8 (mz k):=lL _ _;rw[this] at l;have:Mono ((tc.F.map (z8 (mz k))).app n):=by
    have:=q (mz k);infer_instance
   exact((lx _).mp this) l
  rw[<-tc.fac];exact mono_comp _ _
 refine⟨C,fun Q _ d=>⟨fun{u v} sq=>?_⟩⟩
 let o:(mO d:mP)⟶(ihom B).obj Q:=u;let v0:Δ[d]⟶(ihom A).obj Q:=v;let b:∀k:ℕ,{D:Δ[d]⟶(ihom (tc.F.obj k)).obj Q //
  (mO d).ι≫D=o≫(pre (tc.incl.app k)).app Q}:=Nat.rec ⟨v0≫(pre tc.isoBot.hom).app Q,by
   rw[<-z1,<-sq.w,z1,<-lI,<-pre_map,show tc.isoBot.hom≫f=tc.incl.app (0:ℕ) from (mR (tc.isoBot.hom≫·) tc.fac.symm).trans (Iso.hom_inv_id_assoc _ _)]⟩ fun k prev=>by
   have:=(e k).2 Q d;let m:CommSq (o≫(pre (tc.incl.app (k+1))).app Q) (mO d).ι ((pre (tc.F.map (z8 (mC k)))).app Q) prev.1:=⟨by rw[prev.2,z1,<-lI,<-pre_map];congr 3;exact(tc.incl.naturality (z8 (mC k))).trans (lV _)⟩;exact⟨m.lift,m.fac_left⟩
 have p:∀k:ℕ,(b (k+1)).1≫(pre (tc.F.map (z8 (mC k)))).app Q=(b k).1:=fun k=>by{have:=(e k).2 Q d;exact CommSq.fac_right _}
 let a:Cocone (tc.F⋙z7 Δ[d]):=
  {pt:=Q
   ι:=
    {app:=fun k=>uncurry (b k).1
     naturality:=fun i j g=>by
      dsimp;rw[lV];obtain⟨r,rfl⟩:=Nat.exists_eq_add_of_le (leOfHom g);induction r with
      | zero=>
       have:g=𝟙 i:=lL _ _;rw[this,tc.F.map_id,id_whiskerRight,lU];rfl
      | succ r ih=>
       rw[show g=z8 (le_add_right i r)≫z8 (mC (i+r)) from rfl,tc.F.map_comp,comp_whiskerRight,z1,<-uncurry_pre_app];change _≫uncurry ((b ((i+r)+1)).1≫_)=_;rw[p (i+r)];exact ih (z8 (le_add_right i r))}}
 let c:=ld (z7 Δ[d]) tc.isColimit;refine⟨⟨curry (c.desc a),aT ?_,aT ?_⟩⟩
 · rw[lj,mm];refine(ld (z7 (mO d:mP)) tc.isColimit).hom_ext fun k=>?_
   change(tc.incl.app k▷(mO d:mP))≫_=(tc.incl.app k▷(mO d:mP))≫_;refine(kk (ma _ _ _) (mR (·≫c.desc a) (whisker_exchange _ _).symm)).trans ?_
   rw[z1];refine(mR _ (c.fac a k)).trans ?_;dsimp[a];rw[<-lj,(b k).2,uncurry_pre_app]
 · rw[uncurry_pre_app,mm];refine(mR (fun h=>(h▷Δ[d])≫c.desc a) tc.fac.symm).trans ?_
   rw[comp_whiskerRight,z1];refine(mR _ (c.fac a (0:ℕ))).trans ?_
   dsimp[a,b];rw[uncurry_pre_app];rw[<-z1,<-comp_whiskerRight,Iso.inv_hom_id,id_whiskerRight,lU]
def jw{m k:ℕ}(d:Fin k →o Fin (m+1))(c:ℕ)(e:m<c∧c<m+3):⦋k⦌⟶⦋m+2⦌:=k3 ⟨fun i=>if h:i.1<k then ⟨(d ⟨i.1,h⟩).1,Nat.lt_trans (d ⟨i.1,h⟩).2 (by change m+1<m+3;omega)⟩ else ⟨c,e.2⟩,fun i j f=>by
 have:i.1≤j.1:=f;dsimp;split_ifs with a b;exacts[d.monotone this,mS (Nat.lt_of_lt_of_le (d ⟨i.1,a⟩).2 e.1),by omega,z9]⟩
abbrev jW{m k:ℕ}(α:Fin k →o Fin (m+1)):⦋k⦌⟶⦋m+2⦌:=jw α (m+1) ⟨by omega,by omega⟩
abbrev jV{m k:ℕ}(α:Fin k →o Fin (m+1)):⦋k⦌⟶⦋m+2⦌:=jw α (m+2) ⟨by omega,by omega⟩
def fJ{m k:ℕ}(c:Fin k →o Fin (m+1)):⦋k+1⦌⟶⦋m+2⦌:=k3 ⟨fun i=>if h:i.1<k then ⟨(c ⟨i.1,h⟩).1,Nat.lt_trans (c ⟨i.1,h⟩).2 (by change m+1<m+3;omega)⟩
 else if i.1=k then ⟨m+1,Nat.lt_add_of_pos_right (by decide:0<2)⟩ else ⟨m+2,lS (m+2)⟩,fun i j d=>by
  have:i.1≤j.1:=d;dsimp;by_cases a:i.1<k<;>by_cases b:j.1<k<;>simp only[a,b, ↓ reduceDIte]
  · exact c.monotone this
  · have:(c ⟨i.1,a⟩).1<m+1:=(c ⟨i.1,a⟩).2;split_ifs<;>exact mc (by dsimp;omega)
  · omega
  · split_ifs<;>exact mc (by dsimp;omega)⟩
lemma cH{m k:ℕ}(a:Fin k →o Fin (m+1))(i:Fin (k+2)):((j7 (fJ a)) i).1=if h:i.1<k then (a ⟨i.1,h⟩).1 else if i.1=k then m+1 else m+2:=by
 change(if h:i.1<k then (⟨_,_⟩:Fin (m+3)) else if i.1=k then ⟨_,_⟩ else ⟨_,_⟩).1=_;split_ifs<;>rfl
def cl{m k:ℕ}(a:Fin (k+1) →o Fin (m+1))(p:Fin (k+1)):Fin k →o Fin (m+1):=⟨fun i=>a (p.succAbove i),fun _ _ h=>a.monotone ((kS p).monotone h)⟩
lemma gW{m k:ℕ}(b:Fin (k+2) →o Fin (m+1))(p q:Fin (k+2))(a:p<q):cl (cl b q) (p.castPred (lM a))=cl (cl b p) (q.pred (Fin.ne_zero_of_lt a)):=ka (fun i=>mR b (mT (by
  rcases k with _|k';· exact mL i
  · have c:(p.castPred (lM a)).1=p.1:=rfl;have d:(q.pred (Fin.ne_zero_of_lt a)).1=q.1-1:=rfl;change(q.succAbove ((p.castPred _).succAbove i)).1=(p.succAbove ((q.pred _).succAbove i)).1;rw[aE q,aE p,aE (p.castPred _),aE (q.pred _)];simp only[c,d];have:p.1<q.1:=a;have:=i.2;have:=q.2;split_ifs<;>omega)))
lemma jb{Q:mP}[Q.Quasicategory]{d:ℕ}(k:Fin (d+3))(h0:0<k)(m:k<last (d+2))(b:∀j:Fin (d+3),j≠k->Q _⦋d+1⦌)(h:∀i j (c:i≠k) (hj:j≠k) (a:i<j),Q.δ (i.castPred (lM a)) (b j hj)=Q.δ (j.pred (Fin.ne_zero_of_lt a)) (b i c)):∃τ:Q _⦋d+2⦌,∀j (hj:j≠k),Q.δ j τ=b j hj:=by
 have e:∀{q} (r:Fin (q+2)) (x:Q _⦋q+1⦌),stdSimplex.δ r≫k6 x=k6 (Q.δ r x):=fun r x=>kK ((k5 (stdSimplex.δ r) (k6 x)).trans ((show(k6 x).app _ (lR (stdSimplex.δ r))=Q.δ r (lR (k6 x)) from kL ((k6 x).naturality (lF r).op) (mj (𝟙 _))).trans ((mR (Q.δ r) ((lR (X:=Q)).apply_symm_apply x)).trans ((lR (X:=Q)).apply_symm_apply _).symm)));have f:lD (fun j hj=>k6 (b j hj)):=(horn.isCompatible_iff _).mpr fun i j c hj a=>by rw[e,e,(h i j c hj a).symm]
 obtain⟨g,l⟩:=kN h0 m f.desc;refine⟨lR g,fun j hj=>lR.symm.injective ?_⟩
 rw[<-e,Equiv.symm_apply_apply,<-horn.ι_ι k j hj,z1,show Λ[d+2,k].ι≫g=f.desc from l.symm,f.ι_desc]
lemma ik{Q:mP} [Q.Quasicategory] (K c:ℕ) (P:Fin (K+1)->Q _⦋K+c+1⦌) (T:Fin (c+1)->Q _⦋K+c+1⦌) (n:∀(i j:Fin (K+1)) (e:i<j),Q.δ ⟨i.1,by have:i.1<j.1:=e;have:=j.2;omega⟩ (P j)=Q.δ ⟨j.1-1,by have:=j.2;omega⟩ (P i))
 (o:∀(i:Fin (K+1)) (b:Fin (c+1)),Q.δ ⟨i.1,by have:=i.2;omega⟩ (T b)=Q.δ ⟨K+1+b.1,by have:=b.2;omega⟩ (P i))
 (q:∀(a b:Fin (c+1)) (r:a<b),Q.δ ⟨K+2+a.1,by have:a.1<b.1:=r;have:=b.2;omega⟩ (T b)=Q.δ ⟨K+1+b.1,by have:=b.2;omega⟩ (T a)):
 ∃w:Q _⦋K+c+2⦌,(∀b:Fin (c+1),Q.δ ⟨K+2+b.1,by have:=b.2;omega⟩ w=T b)∧∀p:Fin (K+1),Q.δ ⟨p.1,by have:=p.2;omega⟩ w=P p:=by
 let k:∀j:Fin (K+c+3),j≠⟨K+1,by omega⟩->Q _⦋K+c+1⦌:=fun j f=>if g:j.1<K+1 then P ⟨j.1,g⟩
  else T ⟨j.1- (K+2),by have:j.1≠K+1:=l6 f;have:=j.2;omega⟩
 obtain⟨w,m⟩:=jb (d:=K+c) ⟨K+1,by omega⟩
  (show(0:Fin _)<_ by change 0<K+1;omega)
  (show _<last _ by change K+1<K+c+2;omega) k fun i j u f e=>by
   have hi1:i.1<j.1:=e;have hu1:i.1≠K+1:=l6 u;have hf1:j.1≠K+1:=l6 f;dsimp at hu1 hf1;have v:(i.castPred (lM e)).1=i.1:=rfl;have x:(j.pred (Fin.ne_zero_of_lt e)).1=j.1-1:=rfl;dsimp only[k];split_ifs with t l l
   · exact n ⟨i.1,l⟩ ⟨j.1,t⟩ e
   · omega
   · have h:j.1- (K+2)<c+1:=by have:j.1<K+c+3:=j.2;omega
     exact(o ⟨i.1,l⟩ ⟨j.1- (K+2),h⟩).trans (mR (fun r=>Q.δ r (P ⟨i.1,l⟩)) (mT (show K+1+(j.1- (K+2))=(j.pred _).1 by rw[x];have h2:K+2≤j.1:=Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp t) fun c:K+1=j.1=>f (mT (show j.1=K+1 from c.symm)));omega)))
   · have h:j.1- (K+2)<c+1:=by have:j.1<K+c+3:=j.2;omega
     have s:i.1- (K+2)<c+1:=by omega
     have hnl:¬i.1<K+1:=l;have yP:K+2≤ i.1:=Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp l) fun c:K+1=i.1=>u (mT (show i.1=K+1 from c.symm)));exact(mR (fun r=>Q.δ r (T ⟨j.1- (K+2),h⟩)) (mT (show(i.castPred _).1=K+2+(i.1- (K+2)) by rw[v];omega))).trans ((q ⟨i.1- (K+2),s⟩ ⟨j.1- (K+2),h⟩ (md (show i.1- (K+2)<j.1- (K+2) by have:i.1<j.1:=e;omega))).trans (mR (fun r=>Q.δ r (T ⟨i.1- (K+2),s⟩)) (mT (show K+1+(j.1- (K+2))=(j.pred _).1 by rw[x];have h1:K+2≤ i.1:=Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp l) fun c:K+1=i.1=>u (mT (show i.1=K+1 from c.symm)));have h2:K+3≤j.1:=Nat.succ_le_of_lt (Nat.lt_of_le_of_lt h1 e);omega))))
 exact⟨w,fun b=>(m ⟨K+2+b.1,by omega⟩ (l7 (by change K+2+b.1≠K+1;omega))).trans (by dsimp only[k];rw[zP (by omega)];exact mR T (mT (by change K+2+b.1- (K+2)=b.1;omega))),fun p=>(m ⟨p.1,by omega⟩ (l7 (by change p.1≠K+1;omega))).trans (zO p.2)⟩
lemma jS{m s:ℕ}{Q:mP}(g:Q _⦋0+s+1⦌)(R:∀k,k≤m->(Fin k →o Fin (m+1))->Q _⦋k+s+1⦌->Prop)(h0:∀(f:0≤m) (d:Fin 0 →o Fin (m+1)),R 0 f d g)(E:∀K (F:(Fin K →o Fin (m+1))->Q _⦋K+s+1⦌),(∀(f:K≤m) d,R K f d (F d))->(∀(_:K≤m)(_:0<K) (_:Fin K →o Fin (m+1)) (_:Fin K),True)->∀(C:K+1≤m) (d:Fin (K+1) →o Fin (m+1)),(∀(_:0<K) (i j:Fin (K+1)) (l:i<j),Q.δ ⟨i.1,by have:i.1<j.1:=l;have:=j.2;omega⟩ (F (cl d j))=Q.δ ⟨j.1-1,by have:=j.2;omega⟩ (F (cl d i)))->∃w:Q _⦋K+1+s+1⦌,R (K+1) C d w∧∀p:Fin (K+1),Q.δ ⟨p.1,by have:=p.2;omega⟩ (cast (by rw[Nat.add_right_comm K 1 s]) w:Q _⦋(K+s+1)+1⦌)=F (cl d p)):
 ∃F:∀k,k≤m->(Fin k →o Fin (m+1))->Q _⦋k+s+1⦌,(∀f d,F 0 f d=g)∧(∀k f d,R k f d (F k f d))∧(∀k (f:k+1≤m) d (p:Fin (k+1)),Q.δ ⟨p.1,by have:=p.2;omega⟩ (cast (by rw[Nat.add_right_comm k 1 s]) (F (k+1) f d):Q _⦋(k+s+1)+1⦌)=F k (by omega) (cl d p)):=by
 have B:∀{a b:ℕ}(e:a=b)(x:Q _⦋a+1⦌) (i:Fin (a+2)),Q.δ ⟨i.1,e▸i.2⟩ (cast (by rw[e]) x:Q _⦋b+1⦌)=cast (by rw[e]) (Q.δ i x):=by rintro _ _ rfl _ _;rfl
 suffices ∀K,∃F:∀k,k≤K->k≤m->(Fin k →o Fin (m+1))->Q _⦋k+s+1⦌,(∀a b d,F 0 a b d=g)∧(∀k a b d,R k b d (F k a b d))∧(∀k (a:k+1≤K) (b:k+1≤m) d (p:Fin (k+1)),Q.δ ⟨p.1,by have:=p.2;omega⟩ (cast (by rw[Nat.add_right_comm k 1 s]) (F (k+1) a b d):Q _⦋(k+s+1)+1⦌)=F k (by omega) (by omega) (cl d p)) from
  let ⟨F,a,b,c⟩:=this m;⟨fun k h=>F k h h,fun h=>a h h,fun k h=>b k h h,fun k h=>c k h h⟩
 intro K;induction K with
 | zero=>exact⟨fun k a _ _=>(eq_zero_of_le_zero a:k=0)▸g,fun _ _ _=>rfl,fun k a b d=>by cases eq_zero_of_le_zero a;exact h0 b d,fun _ a _ _ _=>by omega⟩
 | succ K ih=>
  obtain⟨F,D,A,n⟩:=ih;have q:∀(b:K+1≤m) d,∃w:Q _⦋K+1+s+1⦌,R (K+1) b d w∧∀p:Fin (K+1),Q.δ ⟨p.1,by have:=p.2;omega⟩ (cast (by rw[Nat.add_right_comm K 1 s]) w:Q _⦋(K+s+1)+1⦌)=F K z9 (by omega) (cl d p):=fun b d=>E K (fun r=>F K z9 (by omega) r) (fun h r=>A K z9 h r) (fun _ _ _ _=>trivial) b d
   fun f i j l=>by
    rcases K with _|K'; · omega
    have v:=n K' z9 (by omega) (cl d j) ⟨i.1,by have:i.1<j.1:=l;have:=j.2;omega⟩;have y:=n K' z9 (by omega) (cl d i) ⟨j.1-1,by have:=j.2;omega⟩;have hc1:K'+1+s=K'+s+1:=Nat.add_right_comm K' 1 s;have e1:=B hc1 (F (K'+1) z9 (by omega) (cl d j)) ⟨i.1,by have:i.1<j.1:=l;have:=j.2;omega⟩;have t:=mR (cast (by rw[hc1.symm])) (e1.symm.trans v);rw[cast_cast,cast_eq] at t;have e2:=B hc1 (F (K'+1) z9 (by omega) (cl d i)) ⟨j.1-1,by have:=j.2;omega⟩;have u:=mR (cast (by rw[hc1.symm])) (e2.symm.trans y);rw[cast_cast,cast_eq] at u;exact t.trans ((mR (fun r=>cast (by rw[hc1.symm]) (F K' (by omega) (by omega) r)) (gW d i j l)).trans u.symm);
  refine⟨fun k a b d=>if e:k=K+1 then cast (by rw[e]) (q (e▸b) (e▸d)).choose else F k (by omega) b d,fun _ b d=>(zP (by omega)).trans (D _ b d),fun k a b d=>by
   by_cases e:k=K+1; · subst e;exact(mR (R (K+1) b d) (zO rfl)).mpr (q b d).choose_spec.1
   · exact(mR (R k b d) (zP e)).mpr (A k (by omega) b d),fun k a b d p=>by
    by_cases e:k=K
    · subst e;dsimp only;rw[zO rfl,zP (show k≠k+1 by omega)];exact(q b d).choose_spec.2 p
    · dsimp only;rw[zP (show k+1≠K+1 by omega),zP (show k≠K+1 by omega)];exact n k (by omega) b d p⟩
lemma gf{Q:mP} [Q.Quasicategory] (m:ℕ) (f:(Λ[m+2,last (m+2)]:mP)⟶Q) (x:Q _⦋0⦌) (U:f.app (op ⦋1⦌) ⟨mj (fJ (m:=m) (k:=0) ⟨mL,fun a=>mL a⟩),by
   rw[lE];intro C
   rcases(Set.mem_union _ _ _).mp (C.symm▸mr 0) with⟨a,R⟩|he
   · have:=kk (cH (m:=m) (k:=0) ⟨mL,fun i=>mL i⟩ a) (mR Fin.val R)
     rw[zP (not_lt_zero _)] at this;dsimp at this;split_ifs at this
   · exact Nat.succ_ne_zero _ (mR Fin.val (kP he)).symm⟩=Q.σ 0 x):
 ∃g:(Δ[m+2]:mP)⟶Q,Λ[m+2,last (m+2)].ι≫g=f:=by
 let Miss {d} (y:⦋d⦌⟶⦋m+2⦌):=∃v,v≠last (m+2)∧v∉mM y.toOrderHom
 let ev:∀{d}(y:⦋d⦌⟶⦋m+2⦌),Miss y->Q _⦋d⦌:=fun y dp=>f.app _ ⟨mj y,by
  obtain⟨v,G,h2⟩:=dp;rw[lE];intro c
  rcases(Set.mem_union _ _ _).mp (c.symm▸mr v) with h|h
  exacts[h2 h,G (kP h)]⟩
 have Y:∀{d}{b0 b1:⦋d⦌⟶⦋m+2⦌} G h2,(∀i,(j7 b0 i).1=(j7 b1 i).1)->ev b0 G=ev b1 h2:=fun _ _ h=>by{obtain rfl:=kb (fun i=>mT (h i));rfl}
 have N:∀{d} (i:Fin (d+2)){y:⦋d+1⦌⟶⦋m+2⦌}{bd:⦋d⦌⟶⦋m+2⦌} G h2,(∀a,(j7 y (i.succAbove a)).1=(j7 bd a).1)->Q.δ i (ev y G)=ev bd h2:=fun{d} i {y bd} G h2 h=>let h':Miss (lF i≫y):=let ⟨v,v1,v2⟩:=h2;⟨v,v1,fun⟨a,R⟩=>v2 ⟨a,mT (kk (h a) (mR Fin.val R))⟩⟩;(kk (kL (f.naturality (lF i).op) _) (mR (f.app _) (mw rfl))).trans (Y h' h2 h);have b2:∀{k}(e:k≤m) (α:Fin k →o Fin (m+1)),∃v,v∉mM α:=fun e α=>by
  by_contra c;have:=Fintype.card_le_of_surjective α fun v=>Classical.not_not.mp fun h=>c ⟨v,h⟩
  simp at this;omega
 have mA:∀{k},k≤m->∀α:Fin k →o Fin (m+1),Miss (jW α):=fun e α=>by
  obtain⟨v,J⟩:=b2 e α;have dn:v.1<m+1:=v.2;refine⟨⟨v.1,by change v.1<m+3;omega⟩,l7 (by change v.1≠m+2;omega),fun⟨i,S⟩=>?_⟩
  have:=mR Fin.val S;change(if h:i.1<_ then (⟨_,_⟩:Fin (m+3)) else ⟨_,_⟩).1=_ at this;split_ifs at this with g;exacts[J ⟨⟨i.1,g⟩,mT this⟩,mW this (by dsimp;omega)]
 have mB:∀{k} (α:Fin k →o Fin (m+1)),Miss (jV α):=fun α=>⟨⟨m+1,by change m+1<m+3;omega⟩,l7 (by change m+1≠m+2;omega),fun⟨i,S⟩=>by
  have:=mR Fin.val S;change(if h:i.1<_ then (⟨_,_⟩:Fin (m+3)) else ⟨_,_⟩).1=_ at this;split_ifs at this with g;exacts[mW this (Nat.ne_of_lt (α ⟨i.1,g⟩).2),Nat.succ_ne_self (m+1) this]⟩
 have dq:∀{k},k≤m->∀α:Fin k →o Fin (m+1),Miss (fJ α):=fun{k} e α=>by
  obtain⟨v,J⟩:=b2 e α;have dn:v.1<m+1:=v.2;refine⟨⟨v.1,by change v.1<m+3;omega⟩,l7 (by change v.1≠m+2;omega),fun⟨i,S⟩=>?_⟩
  have:=kk (cH α i) (mR Fin.val S);change(if h:i.1<k then (α ⟨i.1,h⟩).1 else if i.1=k then m+1 else m+2)=v.1 at this;by_cases g:i.1<k;· exact J ⟨⟨i.1,g⟩,mT (by rwa[zO g] at this)⟩
  · rw[zP g] at this;split_ifs at this<;>omega
 let L {k:ℕ} (e:k≤m) (α:Fin k →o Fin (m+1)):=ev (jW α) (mA e α);let E {k:ℕ} (α:Fin k →o Fin (m+1)):=ev (jV α) (mB α);let n {k:ℕ} (e:k≤m) (α:Fin k →o Fin (m+1)):=ev (fJ α) (dq e α);let e0:Fin 0 →o Fin (m+1):=⟨mL,fun a=>mL a⟩;have a2:∀{d} (j:Fin (d+1)) (s:Q _⦋d⦌),Q.δ j.castSucc (Q.σ j s)=s:=fun j s=>kL (ky (X:=Q) (i:=j)) s;have t:∀{d} (j:Fin (d+1)) (s:Q _⦋d⦌),Q.δ j.succ (Q.σ j s)=s:=fun j s=>kL (kz (X:=Q) (i:=j)) s;have A:∀{d} (i j:Fin (d+2)),i≤j->∀s:Q _⦋d+2⦌,Q.δ i (Q.δ j.succ s)=Q.δ j (Q.δ i.castSucc s):=fun i j h s=>kL (kO (X:=Q) h) s;have P:∀{d} (i:Fin (d+2)) (j:Fin (d+1)),i.1≤j.1->∀s:Q _⦋d+1⦌,Q.δ i.castSucc (Q.σ j.succ s)=Q.σ j (Q.δ i s):=fun i j h s=>kL (SimplicialObject.δ_comp_σ_of_le (X:=Q) (mc h)) s;have O:∀{d} (i:Fin (d+2)) (j:Fin (d+1)),j.1< i.1->∀s:Q _⦋d+1⦌,Q.δ i.succ (Q.σ j.castSucc s)=Q.σ j (Q.δ i s):=fun i j h s=>kL (SimplicialObject.δ_comp_σ_of_gt (X:=Q) (md h)) s;have ds:∀{k} (p:Fin (k+1)) (i:Fin k),(p.castSucc.succAbove ⟨i.1,by omega⟩).1=(p.succAbove i).1:=fun{k} p i=>by rcases k with _|k';exacts[mL i,by rw[aE,aE];rfl]
 have bs:∀{k} c C (α:Fin (k+1) →o Fin (m+1)) (p:Fin (k+1)) (i:Fin (k+1)),((j7 (jw α c C)) (p.castSucc.succAbove i)).1=((j7 (jw (cl α p) c C)) i).1:=by
  intro k c C α p i;have r:=aE p.castSucc i;have J:∀{q} (β:Fin q →o Fin (m+1)) c C (u:Fin (q+1)),((j7 (jw β c C)) u).1=if h:u.1<q then (β ⟨u.1,h⟩).1 else c:=fun β c C u=>by change(if h:u.1<_ then (⟨_,_⟩:Fin _) else ⟨_,_⟩).1=_;split_ifs<;>rfl
  rw[J,J];have:=i.2;have:=p.2;have:p.castSucc.1=p.1:=rfl;by_cases g:i.1<k
  · have hg':(p.castSucc.succAbove i).1<k+1:=by split_ifs at r<;>omega
    rw[zO hg',zO g];exact mR (fun u:Fin (k+1)=>(α u).1) (@Fin.ext _ ⟨(p.castSucc.succAbove i).1,hg'⟩ (p.succAbove ⟨i.1,g⟩) (by dsimp only;rcases k with _|k';exacts[by omega,by rw[aE p];exact r]))
  · rw[zP (by split_ifs at r<;>omega),zP g]
 have dm:∀{k}(e:k+1≤m) α (p:Fin (k+1)),Q.δ p.castSucc (L e α)=L (by omega) (cl α p):=fun e α p=>N p.castSucc (mA e α) (mA (by omega) (cl α p)) (bs _ _ α p)
 have cd:∀{k} α (p:Fin (k+1)),Q.δ p.castSucc (E α)=E (cl α p):=fun α p=>N p.castSucc (mB α) (mB (cl α p)) (bs _ _ α p)
 have ak:∀{k}(e:k+1≤m) α (p:Fin (k+1)),Q.δ p.castSucc.castSucc (n e α)=n (by omega) (cl α p):=fun{k} e α p=>N p.castSucc.castSucc (dq e α) (dq (by omega) (cl α p)) fun i=>by
  have r:=aE p.castSucc.castSucc i;rw[cH,cH];by_cases g:i.1<k
  · have hg':(p.castSucc.castSucc.succAbove i).1<k+1:=by change _=if i.1<p.1 then _ else _ at r;split_ifs at r<;>omega
    rw[zO hg',zO g];exact mR (fun u:Fin (k+1)=>(α u).1) (@Fin.ext _ ⟨(p.castSucc.castSucc.succAbove i).1,hg'⟩ (p.succAbove ⟨i.1,g⟩) (by dsimp only;rcases k with _|k';exacts[by omega,by rw[aE p];exact r]))
  · have:p.castSucc.castSucc.1=p.1:=rfl;rw[zP (by split_ifs at r<;>omega),zP g]
    by_cases g2:i.1=k<;>[rw[zM (by split_ifs at r<;>omega),zM g2];
     rw[zN (by split_ifs at r<;>omega),zN g2]]
 have bL:∀{k}(e:k≤m) α,Q.δ ⟨k,by omega⟩ (n e α)=E α:=fun{k} e α=>N ⟨k,by omega⟩ (dq e α) (mB α) fun i=>by
  have r:=aE (⟨k,by omega⟩:Fin (k+2)) i;rw[cH];change _=(if h:i.1<k then (⟨_,_⟩:Fin _) else ⟨m+2,_⟩).1;have:=i.2;by_cases g:i.1<k
  · have hg':((⟨k,by omega⟩:Fin (k+2)).succAbove i).1<k:=by dsimp at r;split_ifs at r;omega
    rw[zO hg',zO g];exact mR (fun u:Fin k=>(α u).1) (@Fin.ext _ ⟨_,hg'⟩ ⟨i.1,g⟩ (by dsimp at r ⊢;split_ifs at r;omega))
  · rw[zP (by dsimp at r;split_ifs at r;omega),zP g,zN (by dsimp at r;split_ifs at r;omega)]
 have ai:∀{k}(e:k≤m) α,Q.δ (last (k+1)) (n e α)=L e α:=fun{k} e α=>N (last (k+1)) (dq e α) (mA e α) fun i=>by
  rw[Fin.succAbove_last,cH];change _=(if h:i.1<k then (⟨_,_⟩:Fin _) else ⟨m+1,_⟩).1;have:=i.2;have:i.castSucc.1=i.1:=rfl;by_cases g:i.1<k
  · rw[zO (show i.castSucc.1<k from g),zO g];rfl
  · rw[zP (show ¬i.castSucc.1<k from g),zP g,zM (show i.castSucc.1=k by omega)]
 have cB:L (mz m) e0=x:=kk (ai (mz m) e0) ((mR (Q.δ 1) U).trans (t 0 x));obtain⟨W,c2,a1,b3⟩:=jS (m:=m) (s:=1) (Q.σ 0 (Q.σ 0 x)) (fun k e α w=>Q.δ ⟨k+1,by omega⟩ w=Q.σ ⟨k,by omega⟩ (L e α)∧Q.δ (last (k+2)) w=n e α)
  (fun e α=>by
   obtain rfl:α=e0:=ka (fun a=>mL a);exact⟨(t 0 _).trans (mR _ cB.symm),(O 1 0 Nat.zero_lt_one _).trans ((mR _ (t 0 x)).trans U.symm)⟩)
  fun K F H _ l α a0=>by
   obtain⟨w,I,hp⟩:=ik K 1 (fun p=>F (cl α p)) (Fin.cases (Q.σ ⟨K+1,lS (K+1)⟩ (L l α)) (fun _=>n l α))
    (fun i j D=>by rcases K with _|K';exacts[by omega,a0 (ms _) i j D])
    (fun i b=>by
     fin_cases b
     · exact(P ⟨i.1,by have:=i.2;omega⟩ ⟨K,by omega⟩ (by dsimp;have:=i.2;omega) _).trans ((mR _ (dm l α i)).trans (H (by omega) _).1.symm)
     · exact(ak l α i).trans (H (by omega) _).2.symm)
    (fun a b dl=>by
     have xJ:a.1<b.1:=dl;fin_cases a<;>fin_cases b<;>[cases xJ;exact(ai l α).trans (t ⟨K+1,lS _⟩ _).symm;cases xJ;exact absurd xJ (Nat.lt_irrefl 1)])
   exact⟨w,⟨I 0,I 1⟩,hp⟩
 let V k (e:k≤m) α:Q _⦋k+1⦌:=Q.δ ⟨k,by omega⟩ (W k e α);have c1:∀k (e:k+1≤m) α (p:Fin (k+1)),Q.δ ⟨p.1,by have:=p.2;omega⟩ (V (k+1) e α)=V k (by omega) (cl α p):=fun k e α p=>(A ⟨p.1,by have:=p.2;omega⟩ ⟨k,by omega⟩ (mc (by dsimp;have:=p.2;omega)) _).trans (mR _ (b3 k e α p))
 have c0:∀k (e:k≤m) α,Q.δ (last (k+1)) (V k e α)=E α:=fun k e α=>kk (A ⟨k,by omega⟩ ⟨k+1,by omega⟩ (mc (by dsimp;omega)) _)
  ((mR _ (a1 k e α).2).trans (bL e α))
 let B:Fin (m+1) →o Fin (m+1):=mv;obtain⟨Wf,cn,ck⟩:=ik m 0 (fun p=>V m z9 (cl B p)) (fun _=>E B) (fun i j D=>by rcases m with _|m';exacts[by omega,(c1 m' z9 (cl B j) (i.castPred (lM D))).trans ((mR (V m' (by omega)) (gW B i j D)).trans (c1 m' z9 (cl B i) (j.pred (Fin.ne_zero_of_lt D))).symm)])
  (fun i b=>by fin_cases b;exact(cd B i).trans (c0 m z9 _).symm)
  (fun a b h=>by fin_cases a;fin_cases b;omega)
 obtain⟨M,_,ar,cF⟩:=jS (m:=m) (s:=2) (Q.σ 0 (Q.σ 0 (Q.σ 0 x))) (fun k e α z=>Q.δ ⟨k+1,by omega⟩ z=Q.σ ⟨k,by omega⟩ (n e α)∧Q.δ ⟨k+2,by omega⟩ z=Q.σ ⟨k+1,by omega⟩ (n e α)∧Q.δ (last (k+3)) z=W k e α)
  (fun e α=>by
   obtain rfl:α=e0:=ka (fun a=>mL a);exact⟨(t 0 _).trans (mR _ U.symm),(O 1 0 Nat.zero_lt_one _).trans ((mR _ (t 0 _)).trans ((kL (Q.σ_comp_σ (i:=(0:Fin 1)) (j:=0) z9) x).trans (mR _ U.symm))),(O 2 0 (by decide) _).trans ((mR _ ((O 1 0 Nat.zero_lt_one _).trans (mR _ (t 0 x)))).trans (c2 e e0).symm)⟩)
  fun K F H _ l α a0=>by
   let T:Fin 3->Q _⦋K+3⦌:=fun b=>if b.1=0 then Q.σ ⟨K+1,by omega⟩ (n l α) else if b.1=1 then Q.σ ⟨K+2,by omega⟩ (n l α) else W (K+1) l α
   obtain⟨z,I,hp⟩:=ik K 2 (fun p=>F (cl α p)) T (fun i j D=>by rcases K with _|K';exacts[by omega,a0 (ms _) i j D])
    (fun i b=>by
     fin_cases b
     · exact(P ⟨i.1,by have:=i.2;omega⟩ ⟨K,by omega⟩ (by dsimp;have:=i.2;omega) _).trans ((mR _ (ak l α i)).trans (H (by omega) _).1.symm)
     · exact(P ⟨i.1,by have:=i.2;omega⟩ ⟨K+1,by omega⟩ (by dsimp;have:=i.2;omega) _).trans ((mR _ (ak l α i)).trans (H (by omega) _).2.1.symm)
     · exact(b3 K l α i).trans (H (by omega) _).2.2.symm)
    (fun a b dl=>by
     have xJ:a.1<b.1:=dl;fin_cases a<;>fin_cases b<;>try exact absurd xJ (by decide)
     · exact(a2 ⟨K+2,lS _⟩ _).trans (t ⟨K+1,by change K+1<K+3;omega⟩ _).symm
     · exact(a1 (K+1) l α).1.trans ((mR _ (ai l α).symm).trans (O (last (K+2)) ⟨K+1,by omega⟩ (by change K+1<K+2;omega) _).symm)
     · exact(a1 (K+1) l α).2.trans (t ⟨K+2,by omega⟩ _).symm)
   exact⟨z,⟨I 0,I 1,I 2⟩,hp⟩
 let Z k (e:k≤m) α:Q _⦋k+2⦌:=Q.δ ⟨k,by omega⟩ (M k e α);have df:∀k (e:k+1≤m) α (p:Fin (k+1)),Q.δ ⟨p.1,by have:=p.2;omega⟩ (Z (k+1) e α)=Z k (by omega) (cl α p):=fun k e α p=>(A ⟨p.1,by have:=p.2;omega⟩ ⟨k,by omega⟩ (mc (by dsimp;have:=p.2;omega)) _).trans (mR _ (cF k e α p))
 have c3:∀k (e:k≤m) α,Q.δ ⟨k,by omega⟩ (Z k e α)=n e α:=fun k e α=>kk (A ⟨k,by omega⟩ ⟨k,by omega⟩ z9 _) ((mR _ (ar k e α).1).trans (a2 ⟨k,by omega⟩ _))
 have cA:∀k (e:k≤m) α,Q.δ ⟨k+1,by omega⟩ (Z k e α)=Q.σ ⟨k,by omega⟩ (E α):=fun k e α=>kk (A ⟨k,by omega⟩ ⟨k+1,by omega⟩ (mc (by dsimp;omega)) _)
  ((mR _ (ar k e α).2.1).trans ((P ⟨k,by omega⟩ ⟨k,by omega⟩ z9 _).trans (mR _ (bL e α))))
 have dd:∀k (e:k≤m) α,Q.δ (last (k+2)) (Z k e α)=V k e α:=fun k e α=>kk (A ⟨k,by omega⟩ ⟨k+2,by omega⟩ (mc (by dsimp;omega)) _) (mR _ (ar k e α).2.2)
 obtain⟨Zf,cs,cp⟩:=ik m 1 (fun p=>Z m z9 (cl B p)) (Fin.cases (Q.σ ⟨m+1,lS (m+1)⟩ (E B)) (fun _=>Wf))
  (fun i j D=>by rcases m with _|m';exacts[by omega,(df m' z9 (cl B j) (i.castPred (lM D))).trans ((mR (Z m' (by omega)) (gW B i j D)).trans (df m' z9 (cl B i) (j.pred (Fin.ne_zero_of_lt D))).symm)])
  (fun i b=>by
   fin_cases b
   · exact(P ⟨i.1,by have:=i.2;omega⟩ ⟨m,by omega⟩ (by dsimp;have:=i.2;omega) _).trans ((mR _ (cd B i)).trans (cA m z9 _).symm)
   · exact(ck i).trans (dd m z9 _).symm)
  (fun a b h=>by have xJ:a.1<b.1:=h;fin_cases a<;>fin_cases b<;>[cases xJ;exact(cn 0).trans (t ⟨m+1,lS _⟩ _).symm;cases xJ;exact absurd xJ (Nat.lt_irrefl 1)])
 let τ:Q _⦋m+2⦌:=Q.δ ⟨m+1,by omega⟩ Zf;refine⟨k6 τ,horn.hom_ext _ _ fun j hj=>?_⟩
 have dr:j.1<m+2:=mh (my j) (l6 hj);have hl:(Λ[m+2,last (m+2)].ι≫k6 τ).app _ (horn.face _ j hj)=Q.δ j τ:=(k5 (horn.ι _ j hj) (Λ[m+2,last (m+2)].ι≫k6 τ)).symm.trans ((mR lR ((z1 _ _ _).symm.trans (horn.ι_ι _ j hj=≫k6 τ))).trans ((k5 (stdSimplex.δ j) (k6 τ)).trans ((kL ((k6 τ).naturality (lF j).op) (mj (𝟙 _))).trans (mR (Q.δ j) (lR.apply_symm_apply τ)))));change _=ev (lF j) ⟨j,hj,fun⟨a,R⟩=>l4 j a R⟩;rw[hl];by_cases gj:j.1<m+1
 · refine((A ⟨j.1,by omega⟩ ⟨m,by omega⟩ (mc (by dsimp;omega)) Zf).trans ((mR _ (cp ⟨j.1,gj⟩)).trans (c3 m z9 _))).trans (Y (dq (by omega) (cl B ⟨j.1,gj⟩)) ⟨j,hj,fun⟨a,R⟩=>l4 j a R⟩ fun i=>?_)
   rw[cH];change _=(j.succAbove i).1;rw[aE];have:i.1<m+2:=i.2;by_cases g:i.1<m;· rw[zO g];exact(show ∀v9 (wM:Fin (v9+3))(yY:wM.1<v9+1)(w1:Fin (v9+2))(wD:w1.1<v9),((⟨wM.1,yY⟩:Fin (v9+1)).succAbove ⟨w1.1,wD⟩).1=if w1.1<wM.1 then w1.1 else w1.1+1 by rintro (_|m') wM yY w1 wD;exacts[by omega,aE ⟨wM.1,yY⟩ ⟨w1.1,wD⟩]) m j gj i g
   · rw[zP g];split_ifs<;>omega
 · have hj1:j=⟨m+1,by omega⟩:=mT (show j.1=m+1 by omega);rw[show Q.δ j τ=Q.δ ⟨m+1,by omega⟩ τ from mR (Q.δ · τ) hj1];refine(kk (A ⟨m+1,by omega⟩ ⟨m+1,by omega⟩ z9 Zf) ((mR _ (cs 0)).trans (a2 ⟨m+1,by omega⟩ _))).trans (Y (mB B) ⟨j,hj,fun⟨a,R⟩=>l4 j a R⟩ fun i=>?_)
   change(if h:i.1<m+1 then (⟨i.1,_⟩:Fin _) else ⟨m+2,_⟩).1=(j.succAbove i).1;rw[aE];have:j.1=m+1:=mR Fin.val hj1;have:i.1<m+2:=i.2;by_cases g:i.1<m+1;· rw[zO g,zM (by omega)]
   · rw[zP g,zN (by omega)];dsimp;omega
lemma g9{Q:mP}{d:ℕ}(k:Fin (d+3))(f:(Λ[d+2,k]:mP)⟶Q.op)(o:∀fR:(Λ[d+2,k.rev]:mP)⟶Q,(∀{q} (z:(Λ[d+2,k.rev]:mP) _⦋q⦌),fR.app _ z=Q.opObjEquiv (f.app (op ⦋q⦌) ⟨((opIso ⦋d+2⦌).inv).app (op ⦋q⦌) z.1,by change _∈(Λ[d+2,k].op.preimage (opIso ⦋d+2⦌).inv).obj (op ⦋q⦌);rw[SSet.op_horn k];exact z.2⟩))->∃gR:Δ[d+2]⟶Q,Λ[d+2,k.rev].ι≫gR=fR):∃g:Δ[d+2]⟶Q.op,Λ[d+2,k].ι≫g=f:=by
 let b:=(opIso ⦋d+2⦌).symm;have j:(Subcomplex.image Λ[d+2,k.rev] b.hom)≤Λ[d+2,k].op:=(image_le_iff _ _ _).mpr (zA (SSet.op_horn k).symm);let iH:(Λ[d+2,k.rev]:mP)⟶(Λ[d+2,k].op:mP):=Λ[d+2,k].op.lift (Λ[d+2,k.rev].ι≫b.hom) (image_eq_range _ _▸j);obtain⟨gR,i⟩:=o (iH≫lw f≫ko Q) fun _=>rfl;let g:=b.hom≫lw gR;refine⟨g,?_⟩
 have h:b.hom≫lw b.hom≫ko (Δ[d+2]:mP)=𝟙 _:=kc (fun _ z=>lu (kb (fun a=>(mR (fun u=>u.rev.rev) (mR (j7 (mN z)) a.rev_rev)).trans (rev_rev _))))
 have:Epi iH:=epi_of_epi_fac (f:=Λ[d+2,k.rev].lift (Λ[d+2,k].op.ι≫b.inv) (by
  rw[<-image_eq_range,image_le_iff];intro n y r;change b.inv.app n y∈Λ[d+2,k.rev].obj n;rw[<-SSet.op_horn k];change b.hom.app n (b.inv.app n y)∈Λ[d+2,k].op.obj n;rwa[show b.hom.app n (b.inv.app n y)=y from (kd b.inv_hom_id n) y]))
  ((cancel_mono Λ[d+2,k].op.ι).mp (show(_≫iH)≫Λ[d+2,k].op.ι=𝟙 _≫Λ[d+2,k].op.ι from kc (fun n z=>show(b.inv≫b.hom).app n z.1=z.1 from (kd b.inv_hom_id n) z.1)))
 have p:lw (Λ[d+2,k].ι≫g)=lw f:=(cancel_epi iH).mp ((cancel_mono (ko Q)).mp (by
  have l:iH≫lw Λ[d+2,k].ι=Λ[d+2,k.rev].ι≫b.hom:=rfl
  have m:b.hom≫lw g≫ko Q=gR:=by{dsimp only[g,lw];rw[opFunctor.map_comp,z1,show opFunctor.map (opFunctor.map gR)≫ko Q=ko (Δ[d+2]:mP)≫gR from opFunctorCompOpFunctorIso.hom.naturality gR];exact(z1 _ _ _).symm.trans ((z1 _ _ _).symm.trans (((by simpa only[z1] using h)=≫gR).trans (Category.id_comp gR)))}
  have h1:iH≫lw (Λ[d+2,k].ι≫g)=Λ[d+2,k.rev].ι≫b.hom≫lw g:=(mR (iH≫·) (opFunctor.map_comp Λ[d+2,k].ι g)).trans ((z1 iH (lw Λ[d+2,k].ι) (lw g)).symm.trans ((l=≫lw g).trans (z1 _ _ _)))
  exact(mR (·≫ko Q) h1).trans ((z1 _ _ _).trans ((z1 _ _ _).trans ((mR (Λ[d+2,k.rev].ι≫·) m).trans (i.trans (z1 _ _ _).symm))))))
 have e:=fun c:(Λ[d+2,k]:mP)⟶Q.op=>(mR (opFunctorCompOpFunctorIso.inv.app _≫·) (opFunctorCompOpFunctorIso.hom.naturality c)).trans (Iso.inv_hom_id_assoc _ c)
 exact kk (e _) ((mR (fun u=>opFunctorCompOpFunctorIso.inv.app _≫lw u≫ko _) p).trans (e _))
def ch(m:ℕ):(Λ[m+2,last (m+2)]:mP) _⦋1⦌:=⟨mj (fJ (m:=m) (k:=0) ⟨mL,fun a=>mL a⟩),by
 rw[lE];intro b
 rcases(Set.mem_union _ _ _).mp (b.symm▸mr 0) with⟨a,ha⟩|he
 · have:=kk (cH (m:=m) (k:=0) ⟨mL,fun i=>mL i⟩ a) (mR Fin.val ha)
   rw[zP (not_lt_zero _)] at this;dsimp at this;split_ifs at this
 · exact Nat.succ_ne_zero _ (mR Fin.val (kP he)).symm⟩
def jZ(d:ℕ):⦋1⦌⟶⦋d+2⦌:=k3 ⟨fun i=>⟨i.1,by have:i.1<2:=i.2;change i.1<d+3;omega⟩,fun _ _ h=>h⟩
lemma jO{d:ℕ}{k:Fin (d+3)}(c:k.1=0):mj (jZ d)∈Λ[d+2,k].obj (op ⦋1⦌):=by
 rw[lE];intro b;rcases(Set.mem_union _ _ _).mp (b.symm▸mr (last (d+2))) with⟨a,ha⟩|he
 · have:a.1<2:=a.2;have:a.1=d+2:=mR Fin.val ha;omega
 · have:d+2=k.1:=mR Fin.val (kP he);omega
lemma eE{Q:mP}[Q.Quasicategory](m n:ℕ)(wD:((Λ[m+2,last (m+2)].unionProd (mO n)):mP)⟶Q)(a0:∀v:Fin (n+1),∃x:Q _⦋0⦌,wD.app (op ⦋1⦌) ⟨((ch m).1,mj (k7 ⦋1⦌ ⦋n⦌ v)),mY ⟨(ch m).2,mr _⟩⟩=Q.σ 0 x):∃g:(Δ[m+2]⊗Δ[n]:mP)⟶Q,(Λ[m+2,last (m+2)].unionProd (mO n)).ι≫g=wD:=by
 have U:∀(d:ℕ)(i:Fin 2),(((j7 (fJ (m:=d) (k:=0) ⟨mL,fun a=>mL a⟩)) i.rev).rev).1=i.1:=fun d i=>by
  rw[Fin.val_rev,cH,zP (not_lt_zero _)];have:i.rev.1=1-i.1:=by rw[Fin.val_rev];have:i.1<2:=i.2;change 2-_=_;omega
  rw[this];fin_cases i<;>dsimp<;>omega
 let A₀:=Λ[m+2,(0:Fin (m+3))].unionProd (mO n);let AR:=Λ[m+2,last (m+2)].unionProd (mO n);let A:(Δ[m+2]⊗Δ[n]:mP)≅(Δ[m+2]⊗Δ[n]:mP).op:=((opIso ⦋m+2⦌).symm⊗ᵢ (opIso ⦋n⦌).symm)≪≫Functor.Monoidal.μIso opFunctor _ _;have ai:∀(k:Fin (m+3)),(Λ[m+2,k].unionProd (mO n)).op.preimage A.hom=Λ[m+2,k.rev].unionProd (mO n):=fun k=>(Subcomplex.preimage_comp _ _ _).trans (zQ Subcomplex.unionProd (SSet.op_horn k) (SSet.op_boundary n));let iA:(A₀:mP)⟶(AR.op:mP):=AR.op.lift (A₀.ι≫A.hom) (by rw[<-image_eq_range,image_le_iff,ai,Fin.rev_last]);let wU:(A₀:mP)⟶Q.op:=iA≫lw wD;let w:=SSet.prodStdSimplex.pairingCore.{0} (0:Fin (m+2)) n;let rf:=w.pairing.rankFunction;have I:rf.filtration 0=A₀:=rf.filtration_bot;let K:=Subcomplex.eqToIso I.symm;have O:∀{k}{u v:A₀.N}(hu:u.dim=k)(hv:v.dim=k),u=v->(u.cast hu).simplex=(v.cast hv).simplex:=by rintro _ _ _ _ _ rfl;rfl
 let L:∀j:ℕ,{fj:(rf.filtration j:mP)⟶Q.op //
  lv (I▸rf.filtration_monotone (mz j))≫fj=wU}:= @Nat.rec (fun j=>{fj:(rf.filtration j:mP)⟶Q.op // lv (I▸rf.filtration_monotone (mz j))≫fj=wU}) ⟨K.inv≫wU,by have hk:lv (I▸rf.filtration_monotone (mz 0))≫K.inv=𝟙 _:=kc (fun _ _=>rfl);exact(z1 _ _ _).symm.trans ((hk=≫wU).trans (lU wU))⟩ (fun j ⟨fj,hfj⟩=>
   have T:∀c:rf.Cell j,∃lc:Δ[c.dim+1]⟶Q.op,c.horn.ι≫lc=c.mapHorn≫fj:=fun c=>by
    obtain⟨t,S⟩:=w.equivII.surjective c.s;have B:c.dim=t.d:=by change c.s.1.dim=t.d;rw[<-S];rfl
    have Z:(w.pairing.p c.s).1=t.x:=by rw[<-S];exact(mR z6 (w.pairing_p_equivII t)).trans (SSet.prodStdSimplex.type₁_pairingCore _ t)
    have J:t.x.dim=c.dim+1:=t.hd.trans (mR (·+1) B.symm)
    have Y:c.index.1=t.index.1:=mR Fin.val (Eq.symm (((w.pairing.isUniquelyCodimOneFace c.s).δ_eq_iff (rfl:c.s.1.dim=c.dim) ⟨t.index.1,by change t.index.1<c.dim+2;rw[B];exact Nat.lt_succ_of_lt t.index.2⟩).mp (by
     change(Δ[m+2]⊗Δ[n]).δ _ ((w.pairing.p c.s).1.cast (by rw[Z];exact J)).simplex=c.s.1.simplex;rw[O _ J Z,show c.s.1.simplex=((w.type₂ t).cast B.symm).simplex from by change(c.s.1.cast rfl).simplex=_;exact O rfl B.symm (by rw[<-S];rfl)]
     exact(show ∀d' (e:d'=t.d) l D (hi:t.index.1<d'+2),(Δ[m+2]⊗Δ[n]).δ ⟨t.index.1,hi⟩ (t.x.cast l).simplex=((w.type₂ t).cast D).simplex by rintro _ rfl _ _ _;rfl) c.dim B J B.symm _)))
    have C:=(SSet.prodStdSimplex.pairingCore.isIndex_succ t.x t.hd t.index).mp t.isIndex
    have b1:1≤c.dim:=by
     obtain⟨a,o⟩:=SSet.prodStdSimplex.pairingCore.mem_range_left t.x t.hd ⟨2,by change 2<m+3;omega⟩ (l7 (Nat.succ_ne_zero 1))
     have:a≠t.index.castSucc:=fun e=>by rw[e,C.1] at o;cases o
     have:a≠t.index.succ:=fun e=>by rw[e,C.2.1] at o;cases o
     have:=l6 ‹ a≠t.index.castSucc › ;have:=l6 ‹ a≠t.index.succ ›;have:a.1<t.d+2:=a.2;have:t.index.castSucc.1=t.index.1:=rfl;have:t.index.succ.1=t.index.1+1:=rfl;have:t.index.1<t.d+1:=t.index.2;have:c.dim=t.d:=B;omega
    obtain⟨d₀,hd₀⟩:∃d₀,c.dim=d₀+1:=⟨c.dim-1,by omega⟩
    have ar:c.index<last (c.dim+1):=by change c.index.1<c.dim+1;rw[Y,B];exact t.index.2
    by_cases h0:0<c.index
    · exact(show ∀cd (_:cd=d₀+1) (f:Fin (cd+2)),0<f->f<last (cd+1)->∀g:(Λ[cd+1,f]:mP)⟶Q.op,∃lc,Λ[cd+1,f].ι≫lc=g by
      rintro _ rfl f a b g;exact g9 f g fun R _=>let ⟨σ,hσ⟩:=kN (Fin.rev_last (d₀+2)▸Fin.rev_lt_rev.mpr b) (Fin.rev_zero (d₀+2)▸Fin.rev_lt_rev.mpr a) R;⟨σ,hσ.symm⟩) c.dim hd₀ c.index h0 ar (c.mapHorn≫fj)
    · have X:c.index.1=0:=by change ¬0<c.index.1 at h0;omega
      have a1:t.index=0:=mT (kk Y X);let v0:=(j7 (mN (t.x.cast t.hd).simplex.2)) 0;obtain⟨xv,b0⟩:=a0 v0.rev;let G:⦋1⦌⟶⦋c.dim+1⦌:=k3 ⟨fun i=>⟨i.1,by have:i.1<2:=i.2;change i.1<c.dim+2;omega⟩,fun _ _ h=>h⟩
      have V:(Δ[m+2]⊗Δ[n]:mP).map G.op (lR c.map)=(mj (jZ m),mj (k7 ⦋1⦌ ⦋n⦌ v0)):=by
       rw[k4,O (Z.symm▸J) J Z];have W:∀(y:A₀.N){d1 d2}(l:y.dim=d1+1)(D:y.dim=d2+1)(i:Fin 2) g1 g2,(j7 (mN (y.cast D).simplex.1)) ⟨i.1,g2⟩=(j7 (mN (y.cast l).simplex.1)) ⟨i.1,g1⟩∧(j7 (mN (y.cast D).simplex.2)) ⟨i.1,g2⟩=(j7 (mN (y.cast l).simplex.2)) ⟨i.1,g1⟩:=by
        rintro y d1 d2 l D i;obtain⟨_,_,_,_,rfl⟩:=y.mk_surjective;cases l;cases Nat.succ.inj D;exact fun _ _=>⟨rfl,rfl⟩
       rw[a1] at C;have c10:((j7 (mN (t.x.cast t.hd).simplex.1)) 0).1=((j7 (jZ m)) 0).1:=mR Fin.val C.1;have c11:((j7 (mN (t.x.cast t.hd).simplex.1)) 1).1=((j7 (jZ m)) 1).1:=mR Fin.val C.2.1;have c20:((j7 (mN (t.x.cast t.hd).simplex.2)) 0).1=((j7 (k7 ⦋1⦌ ⦋n⦌ v0)) 0).1:=rfl;have c21:((j7 (mN (t.x.cast t.hd).simplex.2)) 1).1=((j7 (k7 ⦋1⦌ ⦋n⦌ v0)) 1).1:=mR Fin.val C.2.2
       have fi2:∀(P:Fin 2->Prop),P 0->P 1->∀i,P i:=fun P p0 p1 i=>if h0:i=0 then h0▸p0 else (show i=1 from Fin.ext (by have:i.1≠0:=l6 h0;have:i.1<2:=i.2;omega))▸p1
       exact mQ (lu (kb (fi2 _ (((W t.x t.hd _ 0 _ _).1).trans (by change _=(j7 (mN (mj (jZ m)))) 0;rw[k4];exact Fin.ext c10)) (((W t.x t.hd _ 1 _ _).1).trans (by change _=(j7 (mN (mj (jZ m)))) 1;rw[k4];exact Fin.ext c11)))))
        (lu (kb (fi2 _ (((W t.x t.hd _ 0 _ _).2).trans (by change _=(j7 (mN (mj (k7 ⦋1⦌ ⦋n⦌ v0)))) 0;rw[k4];exact Fin.ext c20)) (((W t.x t.hd _ 1 _ _).2).trans (by change _=(j7 (mN (mj (k7 ⦋1⦌ ⦋n⦌ v0)))) 1;rw[k4];exact Fin.ext c21)))))
      have bs:(Δ[m+2]⊗Δ[n]:mP).map G.op (lR c.map)∈A₀.obj (op ⦋1⦌):=V▸mY ⟨jO rfl,trivial⟩
      have M:mj G∈c.horn.obj (op ⦋1⦌):=by
       rw[lE];intro hc
       rcases(Set.mem_union _ _ _).mp (hc.symm▸mr (last (c.dim+1))) with⟨a,o⟩|he
       · have:a.1<2:=a.2;have:a.1=c.dim+1:=mR Fin.val o;omega
       · have:c.dim+1=c.index.1:=mR Fin.val (kP he);omega
      have a2:Q.opObjEquiv ((c.mapHorn≫fj).app _ ⟨mj G,M⟩)=Q.σ 0 xv:=by
       have bL:c.mapHorn.app _ ⟨mj G,M⟩=(lv (I▸rf.filtration_monotone (mz j))).app _ ⟨_,bs⟩:=mw ((kd c.mapHorn_ι _) _);change Q.opObjEquiv (fj.app _ (c.mapHorn.app _ ⟨mj G,M⟩))=_;rw[bL];change Q.opObjEquiv ((lv (I▸rf.filtration_monotone (mz j))≫fj).app _ ⟨_,bs⟩)=_;rw[hfj];refine(mR (wD.app (op ⦋1⦌)) (mw ?_)).trans b0
       change(A.hom.app (op ⦋1⦌) ((Δ[m+2]⊗Δ[n]:mP).map G.op (lR c.map)):(Δ[m+2]⊗Δ[n]) _⦋1⦌)=_;rw[V]
       refine mQ (lu (kb (fun i=>mT ?_))) (lu (kb (fun _=>rfl)))
       have l:=U m i.rev;rw[rev_rev] at l;change(((j7 (mN (mj (jZ m)))) i.rev).rev).1=((j7 (mN (mj (fJ (m:=m) (k:=0) ⟨mL,fun a=>mL a⟩)))) i).1;rw[k4,k4];exact Fin.val_eq_of_eq (Fin.rev_inj.mp (Fin.ext (by rw[rev_rev];exact l.symm)))
      exact(show ∀cd (_:cd=d₀+1) (f:Fin (cd+2)) (_:f.1=0) (g:(Λ[cd+1,f]:mP)⟶Q.op) (hM:mj (k3 (a:=1) (b:=cd+1) ⟨fun i:Fin 2=>⟨i.1,by have:i.1<2:=i.2;change i.1<cd+2;omega⟩,fun _ _ h=>h⟩)∈Λ[cd+1,f].obj (op ⦋1⦌)),Q.opObjEquiv (g.app _ ⟨_,hM⟩)=Q.σ 0 xv->∃lc,Λ[cd+1,f].ι≫lc=g by
       rintro _ rfl f hki g hM hv';obtain rfl:f=0:=mT hki;refine g9 0 g fun R bd=>?_
       let eI:=Subcomplex.eqToIso (mR (fun u=>Λ[d₀+2,u]) (Fin.rev_zero (d₀+2)).symm);suffices ∃gR,Λ[d₀+2,last (d₀+2)].ι≫gR=eI.hom≫R from let ⟨gR,hgR⟩:=this;⟨gR,by rw[show Λ[d₀+2,(0:Fin (d₀+3)).rev].ι=eI.inv≫Λ[d₀+2,last (d₀+2)].ι from rfl,z1,hgR,eI.inv_hom_id_assoc]⟩;exact gf d₀ (eI.hom≫R) xv ((bd _).trans ((mR (fun z=>Q.opObjEquiv (g.app _ z)) (mw (lu ((k4 _ _).symm▸kb (fun i=>mT (U d₀ i)))))).trans hv'))) c.dim hd₀ c.index X (c.mapHorn≫fj) M a2;
   ⟨(rf.isPushout j).desc fj (Limits.Sigma.desc fun c=>(T c).choose)
    (Limits.Sigma.hom_ext _ _ fun c=>by
     change c.ιSigmaHorn≫_=c.ιSigmaHorn≫_;rw[<-z1,c.ι_t,<-(T c).choose_spec,<-z1,c.ι_m,z1,Limits.Sigma.ι_desc]),(z1 (lv (show A₀≤rf.filtration j from I▸rf.filtration_monotone (mz j))) (lv (rf.filtration_monotone (mC j))) _).trans ((mR _ ((rf.isPushout j).inl_desc _ _ _)).trans hfj)⟩)
 let tc:=rf.relativeCellComplex.toTransfiniteCompositionOfShape;let E:(Δ[m+2]⊗Δ[n]:mP)⟶Q.op:=tc.isColimit.desc
  {pt:=Q.op,ι:=
    {app:=fun j=>(L j).1,naturality:=fun i j H=>by
      change tc.F.map H≫(L j).1=(L i).1≫𝟙 _;rw[lV];obtain⟨r,rfl⟩:=Nat.exists_eq_add_of_le (leOfHom H);induction r with
      | zero=>rw[lL H (𝟙 i),tc.F.map_id];exact Category.id_comp _
      | succ r ih=>have xH:tc.F.map (z8 (mC (i+r)))≫(L (i+r+1)).1=(L (i+r)).1:=(rf.isPushout (i+r)).inl_desc _ _ _;rw[show H=z8 (le_add_right i r)≫z8 (mC (i+r)) from rfl,tc.F.map_comp];exact(z1 _ _ _).trans ((mR (tc.F.map _≫·) xH).trans (ih (z8 (le_add_right i r))))}}
 have ak:A₀.ι≫E=wU:=by
  exact(z1 K.hom (tc.incl.app (0:ℕ)) E).trans ((mR (K.hom≫·) (tc.isColimit.fac _ (0:ℕ))).trans (K.hom_inv_id_assoc wU))
 let P:(AR:mP)⟶(A₀.op:mP):=A₀.op.lift (AR.ι≫A.hom) (by rw[<-image_eq_range,image_le_iff,ai,Fin.rev_zero]);refine⟨A.hom≫lw E≫ko Q,?_⟩
 have o:AR.ι≫A.hom≫lw E=P≫lw wU:=by{rw[<-z1,show AR.ι≫A.hom=P≫A₀.op.ι from rfl,z1];congr 1;exact kk (opFunctor.map_comp A₀.ι E) (mR _ ak)}
 suffices h:P≫lw iA≫ko (AR:mP)=𝟙 _ by
  exact(show AR.ι≫A.hom≫lw E≫ko Q=(AR.ι≫A.hom≫lw E)≫ko Q by simp only[z1]).trans ((o=≫ko Q).trans (((mR (P≫·) (opFunctor.map_comp iA (lw wD)))=≫ko Q).trans ((z1 P _ _).trans ((mR (P≫·) ((z1 _ _ _).trans (mR (lw iA≫·) (opFunctorCompOpFunctorIso.hom.naturality wD)))).trans ((z1 P (lw iA) (ko (AR:mP)≫wD)).symm.trans ((z1 (P≫lw iA) (ko (AR:mP)) wD).symm.trans ((((z1 P (lw iA) (ko (AR:mP))).symm.trans h)=≫wD).trans (Category.id_comp wD))))))))
 refine(cancel_mono AR.ι).mp (kc (fun⟨k⟩=>fun z=>?_))
 induction k using lr with|_ q=>
 exact mQ (lu (kb (fun i=>(mR (fun u=>u.rev.rev) (mR (j7 (mN z.1.1)) i.rev_rev)).trans (rev_rev _)))) (lu (kb (fun i=>(mR (fun u=>u.rev.rev) (mR (j7 (mN z.1.2)) i.rev_rev)).trans (rev_rev _))))
lemma dU{A B:mP}(m:ℕ)(t:(Λ[m+2,last (m+2)]:mP)⟶A)(e:A _⦋0⦌)(p:t.app (op ⦋1⦌) (ch m)=A.σ 0 e){l:A⟶B}{b:(Δ[m+2]:mP)⟶B}(c:mJ Λ[m+2,last (m+2)].ι t b l):a6 l:=by
 have:Mono l:=cS c;refine⟨this,fun Q _ n=>⟨fun{u v} sq=>?_⟩⟩
 let d:B⊗(mO n:mP)⟶Q:=uncurry u;let v':A⊗Δ[n]⟶Q:=uncurry v;have k:(l▷(mO n:mP))≫d=(A◁(mO n).ι)≫v':=by{have:=mR uncurry sq.w;rwa[uncurry_pre_app,lj] at this}
 let a:=Subcomplex.unionProd.pushoutObjObj Λ[m+2,last (m+2)] (mO n)
 let h:((Λ[m+2,last (m+2)].unionProd (mO n)):mP)⟶Q:=a.isPushout.desc ((b▷(mO n:mP))≫d) ((t▷Δ[n])≫v') (by
  change(Λ[m+2,last (m+2)].ι▷(mO n:mP))≫(b▷_)≫d=((Λ[m+2,last (m+2)]:mP)◁(mO n).ι)≫(t▷Δ[n])≫v'
  rw[<-z1,<-comp_whiskerRight,c.w,comp_whiskerRight,z1,k,<-z1,<-whisker_exchange,z1])
 obtain⟨g,j⟩:=eE m n h fun f=>by
  let i:Q _⦋0⦌:=v'.app (op ⦋0⦌) (e,mj (k7 ⦋0⦌ ⦋n⦌ f));refine⟨i,?_⟩
  have o:a.inr≫h=(t▷Δ[n])≫v':=a.isPushout.inr_desc _ _ _;have q:=(kd o (op ⦋1⦌)) ((ch m,mj (k7 ⦋1⦌ ⦋n⦌ f)):((Λ[m+2,last (m+2)]:mP)⊗(Δ[n]:mP)) _⦋1⦌);refine q.trans ?_
  change v'.app (op ⦋1⦌)
   (t.app (op ⦋1⦌) (ch m),_)=Q.σ 0 i
  rw[p];have r:(A.σ 0 e,mj (k7 ⦋1⦌ ⦋n⦌ f))=(A⊗Δ[n]).σ 0 (e,mj (k7 ⦋0⦌ ⦋n⦌ f)):=mQ rfl (lu (by
   rw[k4];exact kb (fun _=>rfl)))
  exact(mR (v'.app (op ⦋1⦌)) r).trans (kL (v'.naturality (lG (0:Fin 1)).op) _)
 let L:B⊗Δ[n]⟶Q:=(c.map (z7 Δ[n])).desc g v' (by
  change(Λ[m+2,last (m+2)].ι▷Δ[n])≫g=(t▷Δ[n])≫v';have:Λ[m+2,last (m+2)].ι▷Δ[n]=a.inr≫a.ι:=a.inr_ι.symm;rw[this,z1];exact(mR (a.inr≫·) j).trans (a.isPushout.inr_desc _ _ _))
 refine⟨⟨curry L,aT ?_,aT ?_⟩⟩
 · rw[lj,mm];refine(c.map (z7 (mO n:mP))).hom_ext ?_ ?_
   · change(b▷_)≫(B◁(mO n).ι)≫L=(b▷_)≫d;rw[<-z1,<-whisker_exchange,z1,show(b▷Δ[n])≫L=g from (c.map (z7 Δ[n])).inl_desc _ _ _];have:Δ[m+2]◁(mO n).ι=a.inl≫a.ι:=a.inl_ι.symm;rw[this,z1];exact(mR (a.inl≫·) j).trans (a.isPushout.inl_desc _ _ _)
   · change(l▷_)≫(B◁(mO n).ι)≫L=(l▷_)≫d;rw[<-z1,<-whisker_exchange,z1,show(l▷Δ[n])≫L=v' from (c.map (z7 Δ[n])).inr_desc _ _ _,k]
 · rw[uncurry_pre_app,mm];exact(c.map (z7 Δ[n])).inr_desc _ _ _
lemma fm{Z:mP}(A:Z.Subcomplex){d:ℕ}(r:Fin (d+3))(w:Z _⦋d+2⦌)(I:w∈Z.nonDegenerate (d+2))(H:Z.δ r w∈Z.nonDegenerate (d+1))(F:A.preimage (k6 w)=Λ[d+2,r]):mJ Λ[d+2,r].ι (A.lift (Λ[d+2,r].ι≫k6 w) (by rw[<-image_eq_range,image_le_iff,F])) ((A ⊔ lh w).lift (k6 w) (by rw[Subcomplex.range_eq_ofSimplex,k4];exact le_sup_right)) (lv (le_sup_left:A≤A ⊔ lh w)):=by
 let B:=A ⊔ lh w;let j:(Δ[d+2]:mP)⟶(B:mP):=B.lift (k6 w) (by rw[Subcomplex.range_eq_ofSimplex,k4];exact le_sup_right);have p:∀{n:lH}(z:B.obj n),z.1∈A.obj n∨∃x,j.app n x=z:=by
  intro n z;rcases z.2 with b|hw
  · exact mX b
  · rw[kx] at hw
    obtain⟨f,hf⟩:=hw;exact mY ⟨mj f,mw (by
     change Z.map (mN _).op w=z.1;exact hf)⟩
 have N:∀{n:lH} (l wE:(Δ[d+2]:mP).obj n),j.app n l=j.app n wE->(j.app n l).1∉A.obj n->l=wE:=by
  intro⟨n⟩ l wE t hnA
  induction n using lr with|_ q=>
  have V:l∉Λ[d+2,r].obj (op ⦋q⦌):=fun c=>by rw[<-F] at c;exact hnA c
  have W:wE∉Λ[d+2,r].obj (op ⦋q⦌):=fun c=>by{rw[<-F] at c;exact hnA ((mR Subtype.val t).symm▸c)}
  have k:Z.map (mN l).op w=Z.map (mN wE).op w:=mR z6 t;have M:∀y:(Δ[d+2]:mP) _⦋q⦌,y∉Λ[d+2,r].obj (op ⦋q⦌)->(∃o:⦋q⦌⟶⦋d+2⦌,Epi o∧mN y=o)∨(∃o:⦋q⦌⟶⦋d+1⦌,Epi o∧mN y=o≫lF r):=by
   intro y L;rw[lE,Classical.not_not] at L;let E:=mN y;by_cases G:r∈mM E.toOrderHom
   · exact mX ⟨E,(kq).mpr fun v=>by
     rcases(Set.mem_union _ _ _).mp ((L.symm▸mr v)) with hv|hv
     · exact hv
     · rwa[kP hv],rfl⟩
   · let C:∀v:Fin (d+3),v≠r->Fin (d+2):=fun v hv=>if g:v<r then ⟨v.1,by have:v.1<r.1:=g;omega⟩
     else ⟨v.1-1,by have:r.1<v.1:=mh (zJ g) (l6 hv.symm);omega⟩
     have J:∀v hv,r.succAbove (C v hv)=v:=fun v hv=>mT (by
      rw[aE];have:v.1≠r.1:=l6 hv;have O:(C v hv).1=if v<r then v.1 else v.1-1:=by change(if g:v<r then (⟨_,_⟩:Fin (d+2)) else ⟨_,_⟩).1=_;split_ifs<;>rfl
      by_cases g:v<r
      · have K:(C v hv).1=v.1:=O.trans (zM g)
        exact(zM (K.symm▸show v.1<r.1 from g)).trans K
      · have ai:r.1<v.1:=mh (zJ g) (l6 hv.symm)
        have K:(C v hv).1=v.1-1:=O.trans (zN g);exact(zN (show ¬(C v hv).1<r.1 by omega)).trans ((mR (·+1) K).trans (lA (by omega))))
     let o:⦋q⦌⟶⦋d+1⦌:=k3 ⟨fun i=>C (j7 E i) fun c=>G ⟨i,c⟩,fun Q R T=>(kS r).le_iff_le.mp (by
      rw[J _ (fun e=>G ⟨Q,e⟩),J _ (fun e=>G ⟨R,e⟩)];exact(j8 E) T)⟩
     exact mY ⟨o,(kq).mpr fun a=>by
      rcases(Set.mem_union _ _ _).mp ((L.symm▸mr (r.succAbove a))) with⟨i,hi⟩|he
      · exact⟨i,kE ((J (j7 E i) fun e=>G ⟨i,e⟩).trans hi)⟩
      · exact mG (l4 r a (kP he)),kb (fun i=>(J (j7 E i) fun e=>G ⟨i,e⟩).symm)⟩
  rcases M l V with⟨π₁,_,e1⟩|⟨π₁,_,e1⟩ <;>
   rcases M wE W with⟨π₂,_,e2⟩|⟨π₂,_,e2⟩
  · rw[e1,e2] at k;obtain rfl:=Z.unique_nonDegenerate_map _ π₁ ⟨w,I⟩ rfl π₂ ⟨w,I⟩ k;exact lu (e1.trans e2.symm)
  · rw[e1,e2,op_comp,kZ] at k;have:=Z.unique_nonDegenerate_dim _ π₁ ⟨w,I⟩ rfl π₂ ⟨Z.δ r w,H⟩ k;omega
  · rw[e1,e2,op_comp,kZ] at k;have:=Z.unique_nonDegenerate_dim _ π₂ ⟨w,I⟩ rfl π₁ ⟨Z.δ r w,H⟩ k.symm;omega
  · rw[e1,e2,op_comp,op_comp,kZ,kZ] at k;obtain rfl:=Z.unique_nonDegenerate_map _ π₁ ⟨Z.δ r w,H⟩ rfl π₂ ⟨Z.δ r w,H⟩ k;exact lu (e1.trans e2.symm)
 refine⟨⟨by
  apply(cancel_mono B.ι).mp;rfl⟩,⟨PushoutCocone.IsColimit.mk _
  (fun s=>
   {app:=fun n=>ml fun z=>@dite _ (z.1∈A.obj n) (zX _)
     (fun b=>s.inr.app n ⟨z.1,b⟩)
     (fun b=>s.inl.app n (lZ ((p z).resolve_left b)))
    naturality:=fun S xV h=>kQ _ _ fun z=>by
     dsimp;by_cases b:z.1∈A.obj S
     · have m:(B.toSSet.map h z).1∈A.obj xV:=A.map h b
       rw[zO b,zO m];exact kL (s.inr.naturality h) ⟨z.1,b⟩
     · rw[zP b]
       have D:=k8 ((p z).resolve_left b);have t:j.app xV ((Δ[d+2]:mP).map h _)=B.toSSet.map h z:=(kL (j.naturality h) _).trans (mR (B.toSSet.map h) D);by_cases m:(B.toSSet.map h z).1∈A.obj xV
       · rw[zO m]
         have U:(Δ[d+2]:mP).map h (lZ ((p z).resolve_left b))∈Λ[d+2,r].obj xV:=by{rw[<-F];change((k6 w).app xV ((Δ[d+2]:mP).map h _))∈A.obj xV;exact(show(B.toSSet.map h z).1=(k6 w).app xV ((Δ[d+2]:mP).map h _) from (mR z6 t).symm)▸m}
         refine(mR (s.inr.app xV) (mw (mR z6 t).symm)).trans (((kd s.condition.symm xV) ⟨_,U⟩).trans (kL (s.inl.naturality h) _))
       · rw[zP m]
         have P:=k8 ((p (B.toSSet.map h z)).resolve_left m);exact(mR (s.inl.app xV) (N _ _ (P.trans t.symm) (P.symm▸m))).trans (kL (s.inl.naturality h) _)})
  (fun s=>kc (fun n x=>by
   change @dite _ ((j.app n x).1∈A.obj n) (zX _) _ _=s.inl.app n x;by_cases b:(j.app n x).1∈A.obj n
   · rw[zO b]
     exact((kd s.condition n) ⟨x,by rwa[<-F]⟩).symm
   · rw[zP b]
     have D:=k8 ((p (j.app n x)).resolve_left b);exact mR (s.inl.app n) (N _ x D (D.symm▸b))))
  (fun s=>kc (fun _ y=>zO y.2))
  (fun s u X Y=>kc (fun n z=>by
   dsimp;by_cases b:z.1∈A.obj n
   · rw[zO b];exact(kd Y n) ⟨z.1,b⟩
   · rw[zP b]
     have D:=k8 ((p z).resolve_left b);exact(mR (u.app n) D.symm).trans ((kd X n) _)))⟩⟩
lemma eM{Z:mP}(A:Z.Subcomplex){d:ℕ}(r:Fin (d+3))(j:0<r)(w:Z _⦋d+2⦌)(g:w∈Z.nonDegenerate (d+2))(e:Z.δ r w∈Z.nonDegenerate (d+1))(i:A.preimage (k6 w)=Λ[d+2,r])(h:r=last (d+2)->∃wS:(A:mP) _⦋0⦌,Z.map (fJ (m:=d) (k:=0) ⟨mL,fun a=>mL a⟩).op w=Z.σ 0 wS.1):
 a6 (lv (le_sup_left:A≤A ⊔ lh w)):=by
 have b:=fm A r w g e i;by_cases c:r=last (d+2)
 · subst c;obtain⟨wS,f⟩:=h rfl;exact dU d _ wS (mw f) b
 · exact eA b (dX (SSet.innerAnodyneExtensions.horn_ι j (mh (my r) c)))
lemma bC{Y:mP}(S:Y.Subcomplex){n:ℕ}(s:(aC Y:mP) _⦋n⦌):s∈(Subcomplex.range (ay.map S.ι)).obj (op ⦋n⦌)↔∀(m:ℕ) (φ ψ:Fin (m+1) →o Fin (n+1)) h₁ h₂,s.1.ag m φ ψ h₁ h₂∈S.obj (op ⦋m⦌):=⟨fun⟨u,hu⟩ m φ ψ h₁ h₂=>by
  have f:s.1=(cz.map S.ι).app _ u.1:=(mR z6 hu).symm;exact(show ∀(t:au Y n) (_:t=(cz.map S.ι).app _ u.1) x y,t.ag m φ ψ x y∈S.obj (op ⦋m⦌) by rintro _ rfl _ _;exact(u.1.ag m φ ψ _ _).2) s.1 f h₁ h₂,fun h=>⟨⟨
   {ab:=s.1.ab
    aa:=s.1.aa
    ac:=s.1.ac
    ad:=s.1.ad
    ae:=s.1.ae
    af:=s.1.af
    ag:=fun m φ ψ h₁ h₂=>⟨s.1.ag m φ ψ h₁ h₂,h m φ ψ h₁ h₂⟩
    aj:=fun d e l φ ψ h₁ h₂=>mw (s.1.aj d e l φ ψ h₁ h₂)},⟨s.2.1,fun m a c b g i j k=>mw (s.2.2 m a c b g i j k)⟩⟩,mw (bb rfl rfl fun _ _ _ _ _=>rfl)⟩⟩
lemma gh{X Y:mP}(f:X⟶Y)[Mono f]:Mono (ay.map f):=by
 rw[kM];intro⟨n⟩;rw[lx];induction n using lr with|_ d=>
 intro u v j;have a:=mR z6 j;refine mw (bb (y0 fun i=>mR (fun t:au Y d=>t.ab i) a) (y0 fun i=>y0 fun k=>mR (fun t:au Y d=>t.aa i k) a) fun m b c g h=>?_)
 have e:Injective (f.app (op ⦋m⦌)):=by{rw[<-lx];infer_instance}
 apply e;change((ay.map f).app _ u).1.ag m b c g h=((ay.map f).app _ v).1.ag m b c _ _;congr 1
lemma eL{m:ℕ}(r:Fin (m+2)):∀(d:ℕ){q} (l:Fin (q+1) →o Fin (m+d+3)) (H:Fin (m+d+3)),H.1=r.1+d+1->mM l ∪ {H}=Set.univ->(∃a1,(l a1).1=d)->(∀(p:Fin (q+1) →o Fin (q+1)),(hp:∀a,d+1≤(l (p a)).1)->(∃a1,(l a1).1=d∧∀a,a1≤p a)->mM (fun a:Fin (q+1)=>(⟨(l (p a)).1- (d+1),by have:(l (p a)).1<m+d+3:=(l (p a)).2;have:=hp a;omega⟩:Fin (m+2))) ∪ {r}≠Set.univ)->False:=fun d {q} l H Q E ⟨a1,ha1⟩ hH=>by
 let Y:∀{q}(a0:Fin (q+1)),Fin (q+1) →o Fin (q+1):=fun a0=>⟨fun a=>max a a0,fun _ _ h=>max_le_max_right a0 h⟩
 have a2:∀v:Fin (m+d+3),v.1≠r.1+d+1->∃a,l a=v:=fun v hv=>((Set.mem_union v (mM l) {H}).mp (E.symm▸mr v)).resolve_right fun e=>hv ((mR Fin.val (kP e)).trans Q);let S:=lz fun a:Fin (q+1)=>d+1≤(l a).1
 have bd:S.Nonempty:=by{obtain⟨a,C⟩:=a2 ⟨if r.1=0 then d+2 else d+1,by split_ifs<;>omega⟩ (by dsimp;split_ifs<;>omega);exact⟨a,la ⟨l9 _,by rw[mR Fin.val C];dsimp;split_ifs<;>omega⟩⟩}
 let a0:=S.min' bd;have cd:d+1≤(l a0).1:=(lm (min'_mem S bd)).2;have P:a1≤a0:=zJ fun c=>by have:(l a0).1≤(l a1).1:=l.monotone (mS c);omega
 have J:∀a,d+1≤(l (Y a0 a)).1:=fun a=>zH cd (l.monotone (le_max_right a a0));refine hH (Y a0) J ⟨a1,ha1,fun a=>zH P (le_max_right a a0)⟩ (Set.eq_univ_of_forall fun u=>?_)
 by_cases hu:u=r; · exact Set.mem_union_right _ (Set.mem_singleton_iff.mpr hu)
 obtain⟨a,C⟩:=a2 ⟨u.1+d+1,by have:u.1<m+2:=u.2;change _<m+d+3;omega⟩ (by have:=l6 hu;dsimp;omega);have ck:a0≤a:=min'_le S a (la ⟨l9 _,by rw[mR Fin.val C];dsimp;omega⟩);exact Set.mem_union_left _ ⟨a,mT (by change(l (max a a0)).1- (d+1)=u.1;rw[max_eq_left ck,mR Fin.val C];dsimp;omega)⟩
lemma fc{m:ℕ}(r:Fin (m+2)):∀(d:ℕ){q k} (l:Fin (q+1) →o Fin (m+d+3)) (H:Fin (m+d+3)),H.1=r.1+d+1->mM l ∪ {H}≠Set.univ->(d=0∨d=1∧(0:Fin (m+d+3))∈mM l)->∀(B p:Fin (k+1) →o Fin (q+1)),(∀a,(l (B a)).1=d)->(hp:∀a,d+1≤(l (p a)).1)->mM (fun a:Fin (k+1)=>(⟨(l (p a)).1- (d+1),by have:(l (p a)).1<m+d+3:=(l (p a)).2;have:=hp a;omega⟩:Fin (m+2))) ∪ {r}≠Set.univ:=fun d {q k} l H Q h K B p cB J E=>h (Set.eq_univ_of_forall fun v=>by
 by_cases cA:v.1=d; · exact Set.mem_union_left _ ⟨B 0,mT ((cB 0).trans cA.symm)⟩
 by_cases b0:v=H; · exact Set.mem_union_right _ (Set.mem_singleton_iff.mpr b0)
 by_cases cF:v.1<d
 · rcases K with rfl|⟨rfl,a,C⟩; · omega
   exact Set.mem_union_left _ ⟨a,C.trans (mT (show 0=v.1 from (eq_zero_of_le_zero (by omega)).symm))⟩
 · have:v.1≠r.1+d+1:=fun e=>b0 (mT (e.trans Q.symm))
   rcases(Set.mem_union _ _ _).mp (E.symm▸mr (⟨v.1- (d+1),by have:v.1<m+d+3:=v.2;omega⟩:Fin (m+2))) with⟨a,C⟩|he
   · have:(l (p a)).1- (d+1)=v.1- (d+1):=mR Fin.val C;have:=J a
     exact Set.mem_union_left _ ⟨p a,mT (by omega)⟩
   · have:v.1- (d+1)=r.1:=mR Fin.val (kP he);omega)
lemma fX(m:ℕ)(r:Fin (m+2)):a6 (ay.map Λ[m+1,r].ι):=by
 let Z:=(aC (Δ[m+1]:mP):mP);let A₀:Z.Subcomplex:=Subcomplex.range (ay.map Λ[m+1,r].ι);let A:(Δ[m+1]:mP) _⦋m+1⦌:=mj (𝟙 ⦋m+1⦌);have X:A∈(Δ[m+1]:mP).nonDegenerate (m+1):=by{rw[stdSimplex.mem_nonDegenerate_iff_mono,k4];infer_instance}
 have W:(Δ[m+1]:mP).δ r A∈(Δ[m+1]:mP).nonDegenerate m:=by{rw[stdSimplex.mem_nonDegenerate_iff_mono,show mN ((Δ[m+1]:mP).δ r A)=lF r from rfl];infer_instance}
 let F:Z _⦋m+2⦌:=⟨cV A,jg A⟩;let I:Z _⦋m+3⦌:=⟨cT A,je A⟩;let N:Z _⦋0⦌:=⟨ba _,⟨fun _ _ h _=>l3 h,fun _ _ _ _ t _ _ _=>l3 (t 0 0)⟩⟩;have bL:N∈A₀.obj (op ⦋0⦌):=(bC _ N).mpr fun _ _ _ t _=>by cases t 0 0
 have O:∀(c d:ℕ)(i:Fin 2),((j7 (fJ (m:=m+d) (k:=0) ⟨mL,fun a=>mL a⟩)) i).1=c->c≤d->False:=fun c d i h hd=>by{rw[cH,zP (not_lt_zero _)] at h;split_ifs at h<;>omega}
 have V:∀(d:ℕ)(w:Z _⦋m+d+2⦌)(G:Z.Subcomplex) (ht:N∈G.obj (op ⦋0⦌)),(∀i,w.1.ab i=decide (i.1=d))->(∀i j,w.1.aa i j=decide (i.1=d∧j.1=d))->∀(hm:(ch (m+d)).1∈(G.preimage (k6 w)).obj (op ⦋1⦌)),∃wS:(G:mP) _⦋0⦌,(G.lift ((G.preimage (k6 w)).ι≫k6 w) (by rw[<-image_eq_range,image_le_iff])).app (op ⦋1⦌) ⟨(ch (m+d)).1,hm⟩=(G:mP).σ 0 wS:=fun d w G ht cs bs hm=>⟨⟨N,ht⟩,mw (mw (bb (s:=((k6 w).app (op ⦋1⦌) (ch (m+d)).1).1) (t:=((G:mP).σ 0 ⟨N,ht⟩).1.1) (y0 fun i:Fin 2=>(cs _).trans (decide_eq_false fun h=>O d d i h z9)) (y0 fun i:Fin 2=>y0 fun j:Fin 2=>(bs _ _).trans (decide_eq_false fun h=>O d d i h.1 z9)) fun _ B _ t _=>mG (O d d (B 0) (of_decide_eq_true (kk (bs _ _) (t 0 0))).1 z9)))⟩
 have b1:Z.δ r.succ F∈Z.nonDegenerate (m+1):=(kw _ _).mpr (by
  have:(Z.δ r.succ F).1=cV ((Δ[m+1]:mP).δ r A):=(mR (fun f:⦋m+1⦌⟶⦋m+2⦌=>(aq _).map f.op (cV A)) (kb (fun i=>mT (by
   change(r.succ.succAbove i).1=(if K:i.1=0 then (0:Fin (m+3)) else ⟨(r.succAbove ⟨i.1-1,_⟩).1+1,_⟩).1;rw[aE];have:r.1<m+2:=r.2;have:i.1<m+2:=i.2;split_ifs <;>(try dsimp) <;>(try rw[aE]) <;>(try split_ifs) <;>(simp only[val_succ] at* ;omega))))).trans (ig (lF r) A).symm
  exact this▸(cy _).mpr W)
 have ai:A₀.preimage (k6 F)=Λ[m+2,r.succ]:=by
  ext ⟨n⟩ x;induction n using lr with|_ q=>
  refine(bC Λ[m+1,r] _).trans ?_;rw[lE]
  let l:=(j7 (mN x));refine⟨fun h E=>eL r 0 l r.succ (by change r.1+1=_;omega) E
   ⟨0,by
    rcases(Set.mem_union _ _ _).mp (E.symm▸mr 0) with⟨a,C⟩|he
    · exact mR Fin.val (mD (C▸l.monotone (mx a)) (mx _))
    · cases l5 r (kP he).symm⟩
   fun p J ⟨a1,ha1,yM⟩=>(lE r _).mp (h q (aG a1) p
    (fun _ _=>zM ⟨ha1,ha1⟩) (fun a=>⟨yM a,show(if(l a1).1=0∧(l (p a)).1=0 then true else false)=false from zN fun c=>by have:=J a;have:=c.2;omega⟩)),fun h k B p t D=>(lE r _).mpr (fc r 0 l r.succ (by change r.1+1=_;omega) h (mX rfl) B p
    (fun a=>by have h0:(if(l (B a)).1=0∧(l (B a)).1=0 then true else false)=true:=t a a;by_cases g:(l (B a)).1=0;exacts[g,by rw[zN fun c=>g c.1] at h0;cases h0])
    fun a=>by
     have h0:(if(l (B a)).1=0∧(l (B a)).1=0 then true else false)=true:=t a a
     have g:(l (B a)).1=0:=Classical.byContradiction fun g=>by rw[zN fun c=>g c.1] at h0;cases h0
     have h1:(if(l (B a)).1=0∧(l (p a)).1=0 then true else false)=false:=(D a).2
     have g2:(l (p a)).1≠0:=fun e=>by rw[zM ⟨g,e⟩] at h1;cases h1
     omega)⟩
 let A₁:=A₀ ⊔ lh F;have cn:a6 (lv (le_sup_left:A₀≤A₁)):=eM A₀ r.succ (Fin.succ_pos r) F ((kw _ _).mpr ((cy A).mpr X)) b1 ai fun hrl=>let ⟨wS,ha₀⟩:=V 0 F A₀ bL (fun i=>by change(if i.1=0 then true else false)=decide (i.1=0);split_ifs<;>simp_all) (fun i j=>by change(if i.1=0∧j.1=0 then true else false)=decide (i.1=0∧j.1=0);split_ifs<;>simp_all) (ai.symm▸hrl.symm▸(ch m).2);⟨wS,mR z6 ha₀⟩
 have b2:Z.δ r.succ.succ I∈Z.nonDegenerate (m+2):=(kw _ _).mpr (by
  have:(Z.δ r.succ.succ I).1=cT ((Δ[m+1]:mP).δ r A):=(mR (fun f:⦋m+2⦌⟶⦋m+3⦌=>(aq _).map f.op (cT A)) (kb (fun i=>mT (by
   change(r.succ.succ.succAbove i).1=(if K:i.1≤1 then (⟨i.1,_⟩:Fin (m+4)) else ⟨(r.succAbove ⟨i.1-2,_⟩).1+2,_⟩).1;rw[aE];have:r.1<m+2:=r.2;have:i.1<m+3:=i.2;split_ifs <;>(try dsimp) <;>(try rw[aE]) <;>(try split_ifs) <;>(simp only[val_succ] at* ;omega))))).trans (ii (lF r) A).symm
  exact this▸(cx _).mpr W)
 have ak:A₁.preimage (k6 I)=Λ[m+3,r.succ.succ]:=by
  ext ⟨n⟩ x;induction n using lr with|_ q=>
  refine(or_congr (bC Λ[m+1,r] _) (kx F)).trans ?_
  rw[lE];let l:=(j7 (mN x));refine⟨fun h E=>?_,fun h=>?_⟩
  · have K:l 0=0:=by
     rcases(Set.mem_union _ _ _).mp (E.symm▸mr 0) with⟨a,C⟩|he
     · exact mD (C▸l.monotone (mx a)) (mx _)
     · cases l5 _ (kP he).symm
    obtain⟨a1,ha1⟩:∃a1,l a1=1:=((Set.mem_union (1:Fin (m+4)) (mM l) {r.succ.succ}).mp (E.symm▸mr 1)).resolve_right fun he=>by have:1=r.1+2:=mR Fin.val (kP he);omega
    rcases h with G|⟨f,hf⟩
    · exact eL r 1 l r.succ.succ rfl E ⟨a1,mR Fin.val ha1⟩ fun p J ⟨a1',ha1',yM⟩=>(lE r _).mp (G q (aG a1') p (fun _ _=>zM ⟨ha1',ha1'⟩) fun a=>⟨yM a,show(if(l a1').1=1∧(l (p a)).1=1 then true else false)=false from zN fun c=>by have:=J a;have:=c.2;omega⟩)
    · have M:=mR (fun s:Z _⦋q⦌=>s.1.ab 0) hf;have R:=mR (fun s:Z _⦋q⦌=>s.1.ab a1) hf;change(if(j7 f 0).1=0 then true else false)=(if(l 0).1=1 then true else false) at M;change(if(j7 f a1).1=0 then true else false)=(if(l a1).1=1 then true else false) at R;rw[K] at M;rw[ha1] at R;have g:(j7 f a1).1=0:=Classical.byContradiction fun g=>by rw[zN g] at R;cases R
      have:(j7 f 0).1=0:=eq_zero_of_le_zero (zH (show(j7 f 0).1≤(j7 f a1).1 from (j8 f) (mx a1)) (zA g));rw[zM this] at M;cases M
  · by_cases ar:(0:Fin (m+4))∈mM l
    · exact mX fun k B p t D=>(lE r _).mpr (fc r 1 l r.succ.succ rfl h (mY ⟨rfl,ar⟩) B p (fun a=>by have h0:(if(l (B a)).1=1∧(l (B a)).1=1 then true else false)=true:=t a a;exact Classical.byContradiction fun g=>by rw[zN fun c=>g c.1] at h0;cases h0)
       fun a=>by
        have h0:(if(l (B a)).1=1∧(l (B a)).1=1 then true else false)=true:=t a a
        have g:(l (B a)).1=1:=Classical.byContradiction fun g=>by rw[zN fun c=>g c.1] at h0;cases h0
        have h1:(if(l (B a)).1=1∧(l (p a)).1=1 then true else false)=false:=(D a).2
        have g2:(l (p a)).1≠1:=fun e=>by rw[zM ⟨g,e⟩] at h1;cases h1
        have:(l (B a)).1≤(l (p a)).1:=l.monotone (D a).1;omega)
    · have L:∀a,1≤(l a).1:=fun a=>lB fun c=>ar ⟨a,mT c⟩
      exact mY ⟨k3 ⟨fun a=>⟨(l a).1-1,by have:(l a).1<m+4:=(l a).2;have:=L a;change _<m+3;omega⟩,fun _ _ h=>lg (l.monotone h) 1⟩,mw (bb
       (y0 fun a=>by have:=L a;change(if(l a).1-1=0 then true else false)=if(l a).1=1 then true else false;split_ifs<;>first|rfl|omega)
       (y0 fun a=>y0 fun b=>by have:=L a;have:=L b;change(if(l a).1-1=0∧(l b).1-1=0 then true else false)=if(l a).1=1∧(l b).1=1 then true else false;split_ifs<;>first|rfl|omega)
       fun _ _ _ _ _=>lu (kb (fun a=>mT rfl)))⟩
 let A₂:=A₁ ⊔ lh I;have cp:a6 (lv (le_sup_left:A₁≤A₂)):=eM A₁ r.succ.succ (Fin.succ_pos _) I ((kw _ _).mpr ((cx A).mpr X)) b2 ak fun hrl=>let ⟨wS,ha₀⟩:=V 1 I A₁ (mX bL) (fun i=>by change(if i.1=1 then true else false)=decide (i.1=1);split_ifs<;>simp_all) (fun i j=>by change(if i.1=1∧j.1=1 then true else false)=decide (i.1=1∧j.1=1);split_ifs<;>simp_all) (ak.symm▸hrl.symm▸(ch (m+1)).2);⟨wS,mR z6 ha₀⟩;have b3:A₂= ⊤:=eq_top_iff.mpr fun⟨n⟩ z _=>by
  induction n using lr with|_ q=>
  have xG:∀(q':ℕ)(y:Z _⦋q'⦌),y.1∈(aq Δ[m+1]).nonDegenerate q'->y∈A₂.obj (op ⦋q'⦌):=by
   intro q' y hnd;rcases c8 y.1 y.2 hnd with ⟨e,h⟩|⟨e,h⟩|⟨e,h⟩|⟨_,e,σ,h⟩|⟨_,e,σ,h⟩
   · exact(show ∀(e:q'=0)(y:Z _⦋q'⦌),e▸y.1=ba _->y∈A₂.obj (op ⦋q'⦌) by rintro rfl y h;exact mX (mX ((bC _ y).mpr fun _ _ _ t _=>by have t0:y.1.aa _ _=_:=t 0 0;rw[show y.1=ba _ from h] at t0;cases t0))) e y h
   · exact(show ∀(e:q'=0)(y:Z _⦋q'⦌),e▸y.1=aF _->y∈A₂.obj (op ⦋q'⦌) by rintro rfl y h;exact mX (mX ((bC _ y).mpr fun _ _ _ _ D=>by have d2:y.1.aa _ _=_:=(D 0).2;rw[show y.1=aF _ from h] at d2;cases d2))) e y h
   · exact(show ∀(e:q'=1)(y:Z _⦋q'⦌),e▸y.1=fs _->y∈A₂.obj (op ⦋q'⦌) by rintro rfl y h;exact mX (mX ((bC _ y).mpr fun _ B p t D=>by have P:y.1.aa _ _=_:=t 0 0;have h':y.1.aa _ _=_:=(D 0).2;rw[show y.1=fs _ from h] at P h';have:(B 0).1≤(p 0).1:=(D 0).1;have:(p 0).1<2:=(p 0).2;dsimp[fs] at P h';split_ifs at P h';omega))) e y h
   · exact(show ∀{d}(e:q'=d+1)(y:Z _⦋q'⦌)(x:(Δ[m+1]:mP) _⦋d⦌),e▸y.1=cV x->y∈A₂.obj (op ⦋q'⦌) by rintro _ rfl y x h;exact mX (mY ((kx F).mpr ⟨dQ (mN x),mw (kk (ig _ A) (h.symm▸mR cV (lu rfl)))⟩))) e y σ.1 h
   · exact(show ∀{d}(e:q'=d+2)(y:Z _⦋q'⦌)(x:(Δ[m+1]:mP) _⦋d⦌),e▸y.1=cT x->y∈A₂.obj (op ⦋q'⦌) by rintro _ rfl y x h;exact mY ((kx I).mpr ⟨dP (mN x),mw (kk (ii _ A) (h.symm▸mR cT (lu rfl)))⟩)) e y σ.1 h
  obtain⟨k,α,_,⟨y,hy⟩,rfl⟩:=Z.exists_nonDegenerate z;exact A₂.map α.op (xG k y ((kw _ _).mp hy))
 have:=gh Λ[m+1,r].ι;have:=isIso_of_mono_of_epi (Subfunctor.toRange (ay.map Λ[m+1,r].ι));have:IsIso A₂.ι:=b3▸(Subcomplex.topIso Z).isIso_hom;exact d5 (fy (Subfunctor.toRange (ay.map Λ[m+1,r].ι))) (d5 cn (d5 cp (fy A₂.ι)))
def bx{X:mP}{n:ℕ}(s:au X n):Prop:=∃i j:Fin (n+1),s.ab i=true∧i≤j∧s.ab j=false
def ca{X:mP}{n:ℕ}(s:au X n)(h:bx s):Fin (n+1):=(lz fun i:Fin (n+1)=>s.ab i=true).max'
  (let ⟨i,_,hi,_,_⟩:=h;⟨i,la ⟨l9 _,hi⟩⟩)
lemma iY{X:mP}{n:ℕ}(s:au X n)(e:∀i j,s.ab i=true->s.ab j=true->s.aa i j=true)(h:bx s):(ca s h).1<n:=by
 have⟨i,j,hi,yR,hj⟩:=h;have d:j≤ca s h->False:=fun b=>by{have a:s.ab (ca s h)=true:=(lm (Finset.max'_mem (lz fun c=>s.ab c=true) _)).2;have:=av s ((s.ad j i).trans (s.af i j _ yR b (e i _ hi a)));exact l3 (kk this hj)}
 have:(ca s h).1<j.1:=lt_of_not_ge d;omega
def a3{X:mP}{n:ℕ}(s:au X n)(h:bx s):ℕ:=n- ((ca s h).1+1)
def bD{X:mP}{n:ℕ}(s:(aC X:mP) _⦋n⦌)(h:bx s.1):X _⦋a3 s.1 h⦌:=
 let b:=ca s.1 h;have g:s.1.ab b=true:=(lm (Finset.max'_mem (lz fun i=>s.1.ab i=true) _)).2;have e:=iY s.1 s.2.1 h
 s.1.ag (a3 s.1 h) (aG b)
  ⟨fun a=>⟨b.1+1+a.1,by have f:a.1<a3 s.1 h+1:=a.2;dsimp[a3,b] at f e ⊢ ;omega⟩,fun _ _ d=>Nat.add_le_add_left d (b.1+1)⟩
  (fun _ _=>(s.1.ac b).trans g)
  (fun a=>⟨by
   change b.1≤b.1+1+a.1;omega,k9 fun c=>by
   have:b.1+1+a.1≤b.1:=Fin.le_def.mp (Finset.le_max' (lz fun i=>s.1.ab i=true) ⟨b.1+1+a.1,_⟩ (la ⟨l9 _,av s.1 ((s.1.ad _ _).trans c)⟩));omega⟩)
def fT{X Y:mP}{n:ℕ}(s:(aC Y:mP) _⦋n⦌)(i:¬bx s.1):(aC X:mP) _⦋n⦌:=
 have h:∀(m:ℕ) (d e:Fin (m+1) →o Fin (n+1)),(∀a b,s.1.aa (d a) (d b)=true)->(∀a,d a≤e a∧s.1.aa (d a) (e a)=false)->False:=fun _ d e f g=>i ⟨d 0,e 0,av s.1 (f 0 0),(g 0).1,k9 fun c=>l3 (kk (s.2.1 _ _ (av s.1 (f 0 0)) c) (g 0).2)⟩
 ⟨
  {ab:=s.1.ab
   aa:=s.1.aa
   ac:=s.1.ac
   ad:=s.1.ad
   ae:=s.1.ae
   af:=s.1.af
   ag:=fun m d e f g=>mG (h m d e f g)
   aj:=fun _ m _ d e f g=>mG (h m d e f g)},⟨s.2.1,fun m d _ e f _ g _=>mG (h m d e f g)⟩⟩
lemma e6{X Y:mP}(f:X⟶Y){n:ℕ}(s:(aC Y:mP) _⦋n⦌)(d:¬bx s.1):(ay.map f).app (op ⦋n⦌) (fT s d)=s:=mw (bb rfl rfl fun _ a e b c=>mG (d ⟨a 0,e 0,av s.1 (show s.1.aa (a 0) (a 0)=true from b 0 0),(c 0).1,k9 fun g=>l3
  (kk (s.2.1 _ _ (av s.1 (show s.1.aa (a 0) (a 0)=true from b 0 0)) g)
   (show s.1.aa (a 0) (e 0)=false from (c 0).2))⟩))
def fb{X Y:mP}{n:ℕ}(s:(aC Y:mP) _⦋n⦌)(h:bx s.1)(j:X _⦋a3 s.1 h⦌):(aC X:mP) _⦋n⦌:=
 let b:=ca s.1 h;have p:s.1.ab b=true:=(lm (Finset.max'_mem (lz fun i=>s.1.ab i=true) _)).2;have l:∀{m:ℕ} (e d:Fin (m+1) →o Fin (n+1)),(∀a c,s.1.aa (e a) (e c)=true)->(∀a,e a≤d a∧s.1.aa (e a) (d a)=false)->∀a,b.1+1≤(d a).1:=fun e d g f a=>bT s.1 (s.2.1 _ b (av s.1 (g a a)) p) (f a).1 (f a).2
 ⟨
  {ab:=s.1.ab
   aa:=s.1.aa
   ac:=s.1.ac
   ad:=s.1.ad
   ae:=s.1.ae
   af:=s.1.af
   ag:=fun m e d g f=>let q:⦋m⦌⟶⦋a3 s.1 h⦌:=k3 ⟨fun a=>⟨(d a).1- (b.1+1),by
     have:(d a).1<n+1:=(d a).2;have:=l e d g f a;dsimp[a3,b] at* ;omega⟩,fun a c k=>by
      change(d a).1- (b.1+1)≤(d c).1- (b.1+1);have:(d a).1≤(d c).1:=d.monotone k;omega⟩
    X.map q.op j
   aj:=fun _ _ r _ _ _ _=>by rw[<-kZ,<-op_comp];rfl},⟨s.2.1,fun _ _ _ _ _ _ _ _=>rfl⟩⟩
lemma dv{X Y:mP}(f:X⟶Y){n:ℕ}(s:(aC Y:mP) _⦋n⦌)(h:bx s.1)(g:X _⦋a3 s.1 h⦌)(x:f.app _ g=bD s h):(ay.map f).app (op ⦋n⦌) (fb s h g)=s:=by
 let b:=ca s.1 h;have q:s.1.ab b=true:=(lm (Finset.max'_mem (lz fun i=>s.1.ab i=true) _)).2;have v:=iY s.1 s.2.1 h;let e:Fin (a3 s.1 h+1) →o Fin (n+1):=⟨fun a=>⟨b.1+1+a.1,by have w:a.1<a3 s.1 h+1:=a.2;dsimp[a3,b] at w v ⊢ ;omega⟩,fun _ _ t=>Nat.add_le_add_left t (b.1+1)⟩;refine mw (bb (y0 fun _=>rfl) (y0 fun _=>y0 fun _=>rfl) fun m j ψ p k=>?_)
 have l:∀a,b.1+1≤(ψ a).1:=fun a=>bT s.1 (s.2.1 _ b (av s.1 (show s.1.aa (j a) (j a)=true from p a a)) q) (k a).1 (show s.1.aa (j a) (ψ a)=false from (k a).2)
 let d:⦋m⦌⟶⦋a3 s.1 h⦌:=k3 ⟨fun a=>⟨(ψ a).1- (b.1+1),by have:(ψ a).1<n+1:=(ψ a).2;have:=l a;change _<n- (b.1+1)+1;omega⟩,fun a c u=>by
  change(ψ a).1- (b.1+1)≤(ψ c).1- (b.1+1);have:(ψ a).1≤(ψ c).1:=ψ.monotone u;omega⟩
 have r:e.comp (j7 d)=ψ:=ka (fun a=>mT (by
  have:=l a;change b.1+1+((ψ a).1- (b.1+1))=(ψ a).1;omega))
 refine(kL (f.naturality d.op) g).trans ?_
 change Y.map d.op (f.app _ g)=_;rw[x];refine kk (s.1.aj m (a3 s.1 h) d (aG b) e _ _) ?_
 have p1:∀a c:Fin (m+1),s.1.aa (((aG b).comp (j7 d)) a) (((aG b).comp (j7 d)) c)=true:=fun _ _=>(s.1.ac b).trans q
 have q1:∀a:Fin (m+1),((aG b).comp (j7 d)) a≤ψ a∧s.1.aa (((aG b).comp (j7 d)) a) (ψ a)=false:=fun a=>⟨by change b.1≤(ψ a).1;have:=l a;omega,by rw[<-r];exact k9 fun c=>by have:b.1+1+(j7 d a).1≤b.1:=Fin.le_def.mp (Finset.le_max' (lz fun i=>s.1.ab i=true) (e (j7 d a)) (la ⟨l9 _,av s.1 ((s.1.ad _ _).trans c)⟩));omega⟩
 exact((show ∀ u1 u2 a1 b1 a2 b2,u1=u2->s.1.ag m ((aG b).comp (j7 d)) u1 a1 b1=s.1.ag m ((aG b).comp (j7 d)) u2 a2 b2 by rintro _ _ _ _ _ _ rfl;rfl) _ _ _ _ p1 q1 r).trans (s.2.2 m _ j ψ p1 p q1 k)
lemma fK{X:mP}{n:ℕ}(s₁ s₂:(aC X:mP) _⦋n⦌)(a:s₁.1.ab=s₂.1.ab)(f:s₁.1.aa=s₂.1.aa)(h:bx s₁.1)(d:bD s₁ h=(show a3 s₁.1 h=a3 s₂.1 (by dsimp[bx] at h ⊢ ;rwa[<-a]) by dsimp[a3,ca];congr 1;simp_rw [a])▸bD s₂ (by dsimp[bx] at h ⊢ ;rwa[<-a])):s₁=s₂:=by
 have h2:bx s₂.1:=by dsimp[bx] at h ⊢ ;rwa[<-a]
 have b:=dv (𝟙 X) s₁ h (bD s₁ h) rfl;have c:=dv (𝟙 X) s₂ h2 (bD s₂ h2) rfl;rw[ay.map_id] at b c;change fb s₁ h (bD s₁ h)=s₁ at b;change fb s₂ h2 (bD s₂ h2)=s₂ at c;rw[<-b,<-c];have e:ca s₁.1 h=ca s₂.1 h2:=by{dsimp[ca];congr 1;ext i;simp[a]}
 have g:a3 s₁.1 h=a3 s₂.1 h2:=by dsimp[a3];rw[e]
 rcases s₁ with⟨⟨st1,sb1,r1,sy1,tr1,cv1,l1,ln1⟩,c1⟩;rcases s₂ with⟨⟨st2,sb2,r2,sy2,tr2,cv2,l2,ln2⟩,c2⟩;dsimp at a f d e g ⊢;subst a;subst f;refine mw (bb (y0 fun _=>rfl) (y0 fun _=>y0 fun _=>rfl) fun m j k _ _=>?_)
 exact mR (X.map _) d
lemma ce{X Y:mP}(f:X⟶Y){n:ℕ}(s:(aC X:mP) _⦋n⦌)(h:bx s.1):f.app (op ⦋a3 s.1 h⦌) (bD s h)=bD ((ay.map f).app (op ⦋n⦌) s) h:=by
 dsimp[bD,a3,ca,ay,cz];rfl
lemma gr{A B X Y:mP}{f:A⟶B}{t:A⟶X}{l:X⟶Y}{b:B⟶Y}[Mono f](o:mJ f t b l):(∀m (y:Y.obj m),(∃x,l.app m x=y)∨(∃z,b.app m z=y))∧(∀m (x:X.obj m) (z:B.obj m),l.app m x=b.app m z->∃a,f.app m a=z∧t.app m a=x)∧(∀m (n wF:B.obj m),b.app m n=b.app m wF->(∀x,l.app m x≠b.app m n)->n=wF):=by
 have p:∀m,Injective (f.app m):=fun m=>by{rw[<-lx];infer_instance}
 let R:mP:=
  {obj:=fun m=>X.obj m⊕{v:B.obj m // v∉mM (f.app m)}
   map:=fun{q k} d=>ml fun w=>match w with
    | Sum.inl u=>Sum.inl (X.map d u)
    | Sum.inr ⟨v,_⟩=>
     @dite _ (B.map d v∈mM (f.app k)) (zX _)
     (fun c=>Sum.inl (t.app k (lZ c)))
     (fun c=>Sum.inr ⟨B.map d v,c⟩)
   map_id:=fun _=>kQ _ _ fun w=>by
    rcases w with u|⟨v,hv⟩; · simp
    dsimp;rw[B.map_id];exact zP hv
   map_comp:=fun{q k v4} θ₁ θ₂=>kQ _ _ fun w=>by
    rcases w with u|⟨v,hv⟩; · simp
    dsimp;by_cases e:B.map θ₁ v∈mM (f.app k)
    · have E:=k8 e
      have i:B.map (θ₁≫θ₂) v∈mM (f.app v4):=⟨A.map θ₂ (lZ e),(kL (f.naturality θ₂) _).trans (by dsimp;rw[E,B.map_comp];rfl)⟩
      rw[zO i,zO e];dsimp;congr 1;exact(mR (t.app v4) (p v4 ((k8 i).trans ((kL (f.naturality θ₂) _).trans (by dsimp;rw[E,B.map_comp];rfl)).symm))).trans (kL (t.naturality θ₂) _)
    · rw[zP e];dsimp
      by_cases i:B.map θ₂ (B.map θ₁ v)∈mM (f.app v4)
      · have D:B.map (θ₁≫θ₂) v∈mM (f.app v4):=by rwa[B.map_comp]
        rw[zO D,zO i];congr 1;congr 1;exact p v4 ((k8 D).trans (by
         rw[B.map_comp];exact(k8 i).symm))
      · rw[zP (by rwa[B.map_comp]),zP i];simp}
 let iL:X⟶R:={app:=fun _=>ml Sum.inl,naturality:=fun _ _ _=>rfl};let g:B⟶R:=
  {app:=fun m=>ml fun v=>@dite _ (v∈mM (f.app m)) (zX _)
    (fun c=>Sum.inl (t.app m (lZ c)))
    (fun c=>Sum.inr ⟨v,c⟩)
   naturality:=fun q k d=>kQ _ _ fun v=>by
    dsimp;by_cases e:v∈mM (f.app q)
    · have i:B.map d v∈mM (f.app k):=⟨A.map d (lZ e),(kL (f.naturality d) _).trans (mR (B.map d) (k8 e))⟩
      rw[zO i,zO e];congr 1;exact(mR (t.app k) (p k ((k8 i).trans ((kL (f.naturality d) _).trans (mR (B.map d) (k8 e))).symm))).trans (kL (t.naturality d) _)
    · rw[zP e];rfl}
 have C:f≫g=t≫iL:=kc (fun m a=>by
  dsimp[iL,g];have F:f.app m a∈mM (f.app m):=⟨a,rfl⟩;rw[zO F];congr 2;exact p m (k8 F))
 let I:Y⟶R:=o.desc g iL C;have r:=o.inl_desc g iL C;have J:=o.inr_desc g iL C
 refine⟨fun m y=>by
  obtain⟨j,w,rfl⟩:=kp (o.map ((evaluation _ _).obj m)).isColimit y;rcases j with _|(_|_)
  · exact mY ⟨f.app m w,rfl⟩
  · exact mY ⟨w,rfl⟩
  · exact mX ⟨w,rfl⟩,fun m x z M=>?_,fun m n wF H G=>?_⟩
 · have h:iL.app m x=g.app m z:=kk ((kd J m) x) ((mR (I.app m) M).trans ((kd r m) z));dsimp[iL,g] at h;by_cases c:z∈mM (f.app m)
   · rw[zO c] at h;exact⟨lZ c,k8 c,(Sum.inl.inj h).symm⟩
   · rw[zP c] at h;cases h
 · have h:g.app m n=g.app m wF:=kk ((kd r m) n) ((mR (I.app m) H).trans ((kd r m) wF))
   have K:n∉mM (f.app m):=fun⟨a,s⟩=>G (t.app m a) (by
    rw[<-s];exact((kd o.w m) a).symm)
   have L:wF∉mM (f.app m):=fun⟨a,s⟩=>G (t.app m a) (by
    rw[H,<-s];exact((kd o.w m) a).symm)
   dsimp[g] at h;rw[zP K,zP L] at h;exact mR z6 (Sum.inr.inj h)
lemma gn{ι:Type}{A B:ι->mP}{X Y:mP}(f:∀i,A i⟶B i)[∀i,Mono (f i)]{t: ∐ A⟶X}{l:X⟶Y}{b: ∐ B⟶Y}(H:mJ (lX f) t b l):let F:=ay
 mJ (lX fun i=>F.map (f i))
  (Limits.Sigma.desc fun i=>F.map (me A i≫t))
  (Limits.Sigma.desc fun i=>F.map (me B i≫b)) (F.map l):=by
 let F:=ay;have:Mono l:=cS H;have:=gh l;have N:∀m,Injective ((F.map l).app m):=fun m=>(lx _).mp inferInstance;obtain⟨a0,bd,ar⟩:=gr H;let K:∀(G:ι->mP) m,IsColimit _:=fun G m=>isColimitCofanMkObjOfIsColimit ((evaluation _ _).obj m) G _ (coproductIsCoproduct G);have R:∀{d}{D E:(F.obj Y) _⦋d⦌}(he:D=E) h₁ h₂ (L:a3 D.1 h₁=a3 E.1 h₂) {w:Y _⦋a3 D.1 h₁⦌},w=bD D h₁->(L▸w:Y _⦋a3 E.1 h₂⦌)=bD E h₂:=by intro _ _ _ he _ _ L _ hw;cases he;cases L;exact hw
 have P:∀{U V:mP}(g:U⟶V){wJ xY}(L:wJ=xY)(v:U _⦋wJ⦌),g.app (op ⦋xY⦌) (L▸v)=L▸g.app (op ⦋wJ⦌) v:=by rintro _ _ _ _ _ rfl _;rfl
 have o:∀{m} (y:(F.obj Y).obj m),(∃x,(F.map l).app m x=y)∨∃i z,(F.map (me B i≫b)).app m z=y:=fun{m} y=>by
  rcases m with⟨n⟩;induction n using lr with|_ d=>
  by_cases ht:bx y.1
  · refine(a0 _ (bD y ht)).imp (fun⟨x,C⟩=>⟨fb y ht x,dv l y ht x C⟩) fun⟨z,hz⟩=>?_
    obtain⟨⟨i⟩,zi,rfl⟩:=kp (K B _) z;exact⟨i,fb y ht zi,dv (me B i≫b) y ht zi hz⟩
  · exact mX ⟨fT y ht,e6 l y ht⟩
 have a2:∀{m} x i z,(F.map l).app m x=(F.map (me B i≫b)).app m z->∃a,(F.map (f i)).app m a=z∧(F.map (me A i≫t)).app m a=x:=fun{m} x i z hxz=>by
  rcases m with⟨n⟩;induction n using lr with|_ d=>
  obtain⟨a,haf⟩:∃a,(F.map (f i)).app _ a=z:=by
   by_cases ht:bx z.1
   · have p:x.1.ab=z.1.ab:=mR (fun u:(F.obj Y) _⦋d⦌=>u.1.ab) hxz;have J:bx x.1:=by dsimp[bx] at ht ⊢ ;rwa[p]
     have k:a3 x.1 J=a3 z.1 ht:=by simp only[a3,ca,p]
     obtain⟨ak,Q,_⟩:=bd _ (k▸bD x J) ((me B i).app _ (bD z ht)) ((P l k _).trans ((R hxz J ht k (ce l x J)).trans (ce _ z ht).symm));obtain⟨⟨ia⟩,ai,rfl⟩:=kp (K A _) ak;dsimp at Q;rw[show(lX f).app _ ((me A ia).app _ ai)=(me B ia).app _ ((f ia).app _ ai) from (kd (Limits.Sigma.ι_desc (fun j=>f j≫me B j) ia) _) ai] at Q;obtain⟨rfl,r⟩:=(Cofan.inj_apply_eq_iff_of_isColimit (K B _) _ _).mp Q;exact⟨fb z ht ai,dv (f ia) z ht ai r.symm⟩
   · exact⟨fT z ht,e6 (f i) z ht⟩
  exact⟨a,haf,N _ (by
   have hw:(me A i≫t)≫l=f i≫me B i≫b:=by rw[z1,<-H.w,<-z1,show me A i≫lX f=f i≫me B i from Limits.Sigma.ι_desc (fun j=>f j≫me B j) i,z1]
   exact kk ((kd (F.map_comp (me A i≫t) l) _) a) ((mR (fun g=>(F.map g).app _ a) hw).trans (((kd (F.map_comp (f i) (me B i≫b)) _) a).trans ((mR ((F.map (me B i≫b)).app _) haf).trans hxz.symm))))⟩
 have T:∀{m} wX wL wK wF,(F.map (me B wX≫b)).app m wK=(F.map (me B wL≫b)).app m wF->(∀x,(F.map l).app m x≠(F.map (me B wX≫b)).app m wK)->(me (fun i=>F.obj (B i)) wX).app m wK=(me (fun i=>F.obj (B i)) wL).app m wF:=fun{m} wX wL wK wF hzz hnl=>by
  rcases m with⟨n⟩;induction n using lr with|_ d=>
  let vA:=(F.map (me B wX≫b)).app (op ⦋d⦌) wK;have ht1:bx wK.1:=Classical.byContradiction fun c=>hnl (fT vA c) (e6 l vA c);have p:wK.1.ab=wF.1.ab:=mR (fun u:(F.obj Y) _⦋d⦌=>u.1.ab) hzz;have I:bx wF.1:=by dsimp[bx] at ht1 ⊢ ;rwa[<-p]
  have k:a3 wF.1 I=a3 wK.1 ht1:=by simp only[a3,ca,p]
  have a1:=ar _ ((me B wX).app _ (bD wK ht1)) ((me B wL).app _ (k▸bD wF I)) ((ce _ wK ht1).trans (kk (R hzz.symm I ht1 k (ce _ wF I)) (kk (P b k _) (mR (b.app _) (P (me B wL) k _).symm)))) fun xk bs=>hnl (fb vA ht1 xk) (dv l vA ht1 xk (bs.trans (ce (me B wX≫b) wK ht1)));obtain⟨rfl,r⟩:=(Cofan.inj_apply_eq_iff_of_isColimit (K B _) _ _).mp a1;exact mR _ (fK wK wF p (mR (fun u:(F.obj Y) _⦋d⦌=>u.1.aa) hzz) ht1 r.symm)
 have S:∀{W} (inl:( ∐ fun i=>F.obj (B i))⟶W) (inr:F.obj X⟶W),lX (fun i=>F.map (f i))≫inl=Limits.Sigma.desc (fun i=>F.map (me A i≫t))≫inr->∀{m}{x i z},(F.map l).app m x=(F.map (me B i≫b)).app m z->inr.app m x=inl.app m ((me (fun j=>F.obj (B j)) i).app m z):=fun{W} inl inr r {m x i z} hxz=>by{obtain⟨a,rfl,rfl⟩:=a2 x i z hxz;have:=(kd (me (fun j=>F.obj (A j)) i≫=r) m) a;simpa[<-Category.assoc] using this.symm}
 refine⟨⟨Limits.Sigma.hom_ext _ _ fun i=>by
  exact(Limits.Sigma.ι_desc_assoc (fun j=>F.map (f j)≫me (fun j=>F.obj (B j)) j) i _).trans ((mR (F.map (f i)≫·) (Limits.Sigma.ι_desc (fun j=>F.map (me B j≫b)) i)).trans ((F.map_comp _ _).symm.trans ((mR F.map ((z1 _ _ _).symm.trans (((Limits.Sigma.ι_desc (fun j=>f j≫me B j) i).symm=≫b).trans ((z1 _ _ _).trans ((mR (me A i≫·) H.w).trans (z1 _ _ _).symm))))).trans ((F.map_comp _ _).trans (Limits.Sigma.ι_desc_assoc (fun j=>F.map (me A j≫t)) i _).symm))))⟩,⟨PushoutCocone.IsColimit.mk _
  (fun s=>
   {app:=fun m=>ml fun y=>@dite _ (∃x,(F.map l).app m x=y) (zX _)
     (fun h=>s.inr.app m h.choose) fun h=>let e:=(o y).resolve_left h;s.inl.app m ((me (fun i=>F.obj (B i)) e.choose).app m e.choose_spec.choose),
    naturality:=fun bL O θ=>kQ _ _ fun y=>by
     have fn:=fun{U V:mP}(g:U⟶V) x=>show g.app O (U.map θ x)=V.map θ (g.app bL x) from kL (g.naturality θ) x;dsimp;split_ifs with q M M
     · rw[N O (q.choose_spec.trans ((fn (F.map l) M.choose).trans (mR ((F.obj Y).map θ) M.choose_spec)).symm)];exact fn s.inr M.choose
     · let e:=(o y).resolve_left M
       exact(S s.inl s.inr s.condition (q.choose_spec.trans ((fn (F.map (me B e.choose≫b)) e.choose_spec.choose).trans (mR ((F.obj Y).map θ) e.choose_spec.choose_spec)).symm)).trans ((mR (s.inl.app O) (fn (me (fun i=>F.obj (B i)) e.choose) e.choose_spec.choose)).trans (fn s.inl _))
     · exact(q ⟨(F.obj X).map θ M.choose,(fn (F.map l) M.choose).trans (mR ((F.obj Y).map θ) M.choose_spec)⟩).elim
     · let Z:=(o y).resolve_left M;let e2:=(o ((F.obj Y).map θ y)).resolve_left q
       rw[T _ _ _ _ (e2.choose_spec.choose_spec.trans ((fn (F.map (me B Z.choose≫b)) Z.choose_spec.choose).trans (mR ((F.obj Y).map θ) Z.choose_spec.choose_spec)).symm) fun x C=>q ⟨x,C.trans e2.choose_spec.choose_spec⟩];exact(mR (s.inl.app O) (fn (me (fun i=>F.obj (B i)) Z.choose) Z.choose_spec.choose)).trans (fn s.inl _)})
  (fun s=>Limits.Sigma.hom_ext _ _ fun i=>kc (fun m z=>by
   have hb:(Limits.Sigma.desc fun j=>F.map (me B j≫b)).app m ((me (fun j=>F.obj (B j)) i).app m z)=(F.map (me B i≫b)).app m z:=(kd (Limits.Sigma.ι_desc (fun j=>F.map (me B j≫b)) i) m) z;dsimp;split_ifs with h
   · exact S s.inl s.inr s.condition (h.choose_spec.trans hb)
   · let e:=(o _).resolve_left h;exact mR (s.inl.app m) (T _ i _ z (e.choose_spec.choose_spec.trans hb) fun x C=>h ⟨x,C.trans e.choose_spec.choose_spec⟩)))
  (fun s=>kc (fun m x=>by
   dsimp;rw[zO ⟨x,rfl⟩];exact mR (s.inr.app m) (N m (Exists.choose_spec (⟨x,rfl⟩:∃x',(F.map l).app m x'=(F.map l).app m x)))))
  (fun s u u1 u2=>kc (fun m y=>by
   dsimp;split_ifs with h
   · exact kk (mR (u.app m) h.choose_spec) ((kd u2 m) _)
   · let e:=(o y).resolve_left h
     exact kk (mR (u.app m) e.choose_spec.choose_spec) (kk (mR (u.app m) ((kd (Limits.Sigma.ι_desc (fun j=>F.map (me B j≫b)) e.choose) m) e.choose_spec.choose)) ((kd (me (fun j=>F.obj (B j)) e.choose≫=u1) m) e.choose_spec.choose))))⟩⟩
lemma fu(D:ℕ⥤mP){c:Cocone D}(H:IsColimit c):Nonempty (IsColimit (ay.mapCocone c)):=by
 let F:=ay
 exact⟨evaluationJointlyReflectsColimits _ fun m=>by
  rcases m with⟨n⟩;induction n using lr with|_ d=>
  refine Types.FilteredColimit.isColimitOf _ _ (fun y=>?_) (fun i j u v R=>?_)
  · by_cases a:bx y.1
    · let B:=ld ((evaluation _ _).obj (op ⦋a3 y.1 a⦌)) H
      obtain⟨i,I,T⟩:=kp B (bD y a);exact⟨i,fb y a I,(dv (c.ι.app i) y a I T).symm⟩
    · exact⟨(0:ℕ),fT y a,(e6 (c.ι.app (0:ℕ)) y a).symm⟩
  · let e:=max i j
    let X:=(F.obj (D.obj e)).map (𝟙 _) ((F.map (D.map (z8 (le_max_left i j)))).app _ u);let v0:=(F.map (D.map (z8 (le_max_right i j)))).app _ v
    have Q:(F.map (c.ι.app e)).app _ ((F.map (D.map (z8 (le_max_left i j)))).app _ u)=(F.map (c.ι.app i)).app _ u:=by{rw[<-z3,<-lI,<-F.map_comp,c.w]}
    have S:(F.map (c.ι.app e)).app _ v0=(F.map (c.ι.app j)).app _ v:=by{dsimp[v0];rw[<-z3,<-lI,<-F.map_comp,c.w]}
    have A:=Q.trans (R.trans S.symm);let b:=(F.map (D.map (z8 (le_max_left i j)))).app _ u;have r:b.1.ab=v0.1.ab:=mR (fun w:(F.obj c.pt) _⦋d⦌=>w.1.ab) A;have E:b.1.aa=v0.1.aa:=mR (fun w:(F.obj c.pt) _⦋d⦌=>w.1.aa) A;by_cases a:bx b.1
    · have xU:bx v0.1:=by dsimp[bx] at a ⊢ ;rwa[<-r]
      have l:a3 b.1 a=a3 v0.1 xU:=by
       have P:ca b.1 a=ca v0.1 xU:=by dsimp[ca];simp only[r]
       dsimp[a3];rw[P]
      have M:(c.ι.app e).app (op ⦋a3 b.1 a⦌) (bD b a)=(c.ι.app e).app (op ⦋a3 b.1 a⦌) (l.symm▸bD v0 xU):=by
       have J:∀{o p:(F.obj c.pt) _⦋d⦌}(_:o=p)(k:bx o.1)(h₂:bx p.1){g h:ℕ}(K:a3 o.1 k=g) (x:a3 p.1 h₂=h) (s:g=h) {q:c.pt _⦋g⦌},q=K▸bD o k->(s▸q:c.pt _⦋h⦌)=x▸bD p h₂:=by{rintro _ _ rfl _ _ _ _ rfl x rfl _ rfl;cases x;rfl}
       have z:∀{g h:ℕ}(s:g=h) (q:(D.obj e) _⦋g⦌),(c.ι.app e).app (op ⦋h⦌) (s▸q)=s▸(c.ι.app e).app (op ⦋g⦌) q:=by{rintro _ _ rfl _;rfl}
       rw[z l.symm _];exact(ce (c.ι.app e) b a).trans (J A.symm xU a rfl rfl l.symm (ce (c.ι.app e) v0 xU)).symm
      let B:=ld ((evaluation _ _).obj (op ⦋a3 b.1 a⦌)) H;obtain⟨U,N⟩:=(isColimit_eq_iff' B _ _).mp M;obtain⟨f,O⟩:=N;refine⟨U,z8 (le_max_left i j)≫f,z8 (le_max_right i j)≫f,?_⟩
      change(F.map (D.map (z8 (le_max_left i j)≫f))).app _ u=(F.map (D.map (z8 (le_max_right i j)≫f))).app _ v
      simp only[D.map_comp,F.map_comp,NatTrans.comp_app,z3];refine fK ((F.map (D.map f)).app _ b) ((F.map (D.map f)).app _ v0) r E a ?_
      have z:∀{t C:ℕ}(G:t=C) (q:(D.obj e) _⦋t⦌),(D.map f).app (op ⦋C⦌) (G▸q)=G▸(D.map f).app (op ⦋t⦌) q:=by{rintro _ _ rfl _;rfl}
      exact kk (ce (D.map f) b a) (O.trans ((z l.symm _).trans (mR (l.symm▸·) (ce (D.map f) v0 xU))))
    · refine⟨e,z8 (le_max_left i j),z8 (le_max_right i j),mw
      (bb r E fun _ V W k h₂=>mG (a ⟨V 0,W 0,av b.1 (k 0 0),(h₂ 0).1,k9 fun L=>l3 (kk (b.2.1 _ _ (av b.1 (k 0 0)) L)
       (h₂ 0).2)⟩))⟩⟩
lemma e8{X Y:mP}{f:X⟶Y}(o:anodyneExtensions.{0} f):a6 (ay.map f):=by
 rw[anodyneExtensions_eq_retracts_transfiniteCompositionsOfShape] at o;obtain⟨X',Y',g,hr,⟨tc⟩⟩:=o;have s:∀{U V:mP}{u:U⟶V},(MorphismProperty.coproducts.{0} kY).pushouts u->a6 (ay.map u):=by
  rintro U V u ⟨A,B,s0,t,b,hs,hpo0⟩;have a:mJ s0 t b u:=hpo0.flip;rw[MorphismProperty.coproducts_iff] at hs;obtain⟨ι,v⟩:=hs;cases v with
  | mk v8 v3 wW w5 hc₁ hc₂ φ xE=>
  have l:∀i,a6 (ay.map (φ.app ⟨i⟩))∧Mono (φ.app ⟨i⟩):=fun i=>by
   have y:∀{U V:mP}(w:U⟶V),kY w->a6 (ay.map w)∧Mono w:=by{intro _ _ _ p;simp only[modelCategoryQuillen.J,iSup_iff] at p;obtain⟨m,⟨r⟩⟩:=p;exact⟨fX m r,inferInstance⟩}
   exact y _ (xE ⟨i⟩)
  have:∀i,Mono (φ.app ⟨i⟩):=fun i=>(l i).2;let e:( ∐ fun i:ι=>v8.obj ⟨i⟩)≅wW.pt:=(lC (Discrete.functor fun i:ι=>v8.obj ⟨i⟩)).coconePointUniqueUpToIso ((IsColimit.precomposeInvEquiv (Discrete.natIso fun⟨_⟩=>Iso.refl _) _).symm hc₁);let d:( ∐ fun i:ι=>v3.obj ⟨i⟩)≅w5.pt:=(lC (Discrete.functor fun i:ι=>v3.obj ⟨i⟩)).coconePointUniqueUpToIso ((IsColimit.precomposeInvEquiv (Discrete.natIso fun⟨_⟩=>Iso.refl _) _).symm hc₂);let s1:wW.pt⟶w5.pt:=hc₁.desc ⟨w5.pt,φ≫w5.ι⟩;change mJ s1 t b u at a;have n:(lX fun i:ι=>φ.app ⟨i⟩)≫d.hom=e.hom≫s1:=by
   refine Limits.Sigma.hom_ext _ _ fun i=>?_
   have h:me (fun j:ι=>v8.obj ⟨j⟩) i≫e.hom=wW.ι.app ⟨i⟩:=by{dsimp[e];simp}
   have k:me (fun j:ι=>v3.obj ⟨j⟩) i≫d.hom=w5.ι.app ⟨i⟩:=by{dsimp[d];simp}
   rw[<-z1,(show me (fun j:ι=>v8.obj ⟨j⟩) i≫lX (fun j:ι=>φ.app ⟨j⟩)=φ.app ⟨i⟩≫me (fun j:ι=>v3.obj ⟨j⟩) i by simp),z1,k,<-z1,h,hc₁.fac ⟨w5.pt,φ≫w5.ι⟩ ⟨i⟩];rfl
  have x:mJ (lX fun i:ι=>φ.app ⟨i⟩) (e.hom≫t) (d.hom≫b) u:=⟨⟨by
   rw[<-z1,n,z1,a.w,z1]⟩,⟨PushoutCocone.IsColimit.mk _
   (fun c=>a.desc (d.inv≫c.inl) c.inr (by
    rw[<-cancel_epi e.hom,<-z1,<-n,z1,Iso.hom_inv_id_assoc,c.condition,z1]))
   (fun c=>by rw[z1,a.inl_desc,Iso.hom_inv_id_assoc])
   (fun c=>a.inr_desc _ _ _)
   (fun c w h k=>a.hom_ext
    (by rw[<-cancel_epi d.hom,<-z1,h,a.inl_desc,Iso.hom_inv_id_assoc])
    (k.trans (a.inr_desc _ _ _).symm))⟩⟩
  exact eA (gn (fun i:ι=>φ.app ⟨i⟩) x) (hI _ fun i=>(l i).1)
 have q:=Classical.choice (fu tc.F tc.isColimit);let z:a6.TransfiniteCompositionOfShape ℕ (ay.map g):=
  {F:=tc.F⋙ay
   isoBot:=ay.mapIso tc.isoBot
   incl:=Functor.whiskerRight tc.incl ay
   isColimit:=q
   map_mem:=fun j C=>s (tc.map_mem j C)
   fac:=by
    dsimp;rw[<-ay.map_comp];exact mR ay.map tc.fac}
 exact ie
  {i:=ay.mapArrow.map hr.i
    ,r:=ay.mapArrow.map hr.r,retract:=kk (ay.mapArrow.map_comp hr.i hr.r) ((mR ay.mapArrow.map hr.retract).trans (ay.mapArrow.map_id _))}
    (f6 z)
def ic(X:mP):aq X⊗Δ[1]⟶aq X where
 app _:=ml fun⟨s,b⟩=>let d:=(j7 (mN b))
  {ab:=fun i=>if d i=0 then false else s.ab i
   aa:=fun i j=>if d i=0∨d j=0 then false else s.aa i j
   ac:=fun i=>by
    by_cases h:d i=0
    · simp[h]
    · rw[zN (by rintro(c|c)<;>exact h c),zN h];exact s.ac i
   ad:=fun i j=>by
    by_cases e:d i=0<;>by_cases g:d j=0<;>simp[e,g,s.ad]
   ae:=fun i j k r u=>by
    by_cases e:d i=0; · simp[e] at r
    by_cases g:d j=0; · simp[g] at r
    by_cases o:d k=0; · simp[o] at u
    simp only[e,g,o,or_self, ↓reduceIte] at r u ⊢;exact s.ae i j k r u
   af:=fun i j k v y h=>by
    by_cases e:d i=0; · simp[e] at h
    by_cases o:d k=0; · simp[o] at h
    have g:d j≠0:=fun c=>e (mD (c▸d.monotone v) (mx _));simp only[e,g,o,or_self, ↓reduceIte] at h ⊢;exact s.af i j k v y h
   ag:=fun m p q l f=>s.ag m p q
    (fun a c=>by have:=l a c;split_ifs at this;exact this)
    (fun a=>⟨(f a).1,by
     have n:d (p a)≠0:=fun c=>by have:=l a a;simp[c] at this
     have t:d (q a)≠0:=fun c=>n (mD (c▸d.monotone (f a).1) (mx _));have:=(f a).2;rwa[zN (by rintro(c|c);exact n c;exact t c)] at this⟩)
   aj:=fun w x z p q l f=>s.aj w x z p q
    (fun a c=>by have:=l a c;split_ifs at this;exact this)
    (fun a=>⟨(f a).1,by
     have n:d (p a)≠0:=fun c=>by have:=l a a;simp[c] at this
     have t:d (q a)≠0:=fun c=>n (mD (c▸d.monotone (f a).1) (mx _));have:=(f a).2;rwa[zN (by rintro(c|c);exact n c;exact t c)] at this⟩)}
 naturality _ _ _:=rfl
lemma iX(X:mP): ι₀≫ic X=mF (ba X):=kc (fun _ _=>by
  exact bb rfl rfl fun _ _ _ a _=>mG (l3 (a 0 0)))
lemma i6(X:mP): ι₁≫ic X=𝟙 (aq X):=kc (fun _ u=>by
  refine bb (y0 fun i=>?_) (y0 fun i=>y0 fun j=>?_) fun _ _ _ _ _=>rfl
  · exact(zN (l5 (0:Fin 1)):(if(1:Fin 2)=0 then false else u.ab i)=u.ab i)
  · exact(zN (fun h:(1:Fin 2)=0∨(1:Fin 2)=0=>h.elim (l5 (0:Fin 1)) (l5 (0:Fin 1))):
    (if(1:Fin 2)=0∨(1:Fin 2)=0 then false else u.aa i j)=u.aa i j))
lemma cr{A:mP}(a:A _⦋0⦌)(H:A⊗Δ[1]⟶A)(h0:ι₀≫H=mF a)(b:ι₁≫H=𝟙 A):lb A:=cv a ⟨H,h0,b⟩
lemma bZ(X:mP):lb (aq X):=cr (ba X) (ic X)
  (iX X) (i6 X)
lemma en{X:mP}(y:(aq X) _⦋0⦌):y=ba X∨y=aF X:=by
 have a:∀i:Fin 1,i=0:=eq_zero;cases b:y.ab 0
 · left;exact bb (s:=y) (t:=ba X) (y0 fun i=>(mR y.ab (a i)).trans b) (y0 fun i=>y0 fun j=>by rw[a i,a j,y.ac];exact b) fun _ c _ d _=>mG (by
    have:=d 0 0;rw[a (c 0),y.ac,b] at this;cases this)
 · right;exact bb (s:=y) (t:=aF X) (y0 fun i=>(mR y.ab (a i)).trans b) (y0 fun i=>y0 fun j=>by rw[a i,a j,y.ac];exact b) fun _ c f _ e=>mG (by
    have:=(e 0).2;rw[a (c 0),a (f 0),y.ac,b] at this;cases this)
def cW{X:mP}{n:ℕ}(u:au X n):au X (n+1) where
 ab:=Fin.cases false u.ab
 aa:=Fin.cases (fun _=>false) (fun i=>Fin.cases false (u.aa i))
 ac i:=by cases i using Fin.cases with|zero=>rfl|succ j=>exact u.ac j
 ad:=Fin.cases (Fin.cases rfl fun _=>rfl)
  (fun i=>Fin.cases rfl fun j=>u.ad i j)
 ae:=Fin.cases (fun _ _ h=>l3 h)
  (fun i=>Fin.cases (fun _ h=>l3 h)
   (fun j=>Fin.cases (fun _ h=>l3 h) fun k=>u.ae i j k))
 af:=Fin.cases (fun _ _ _ _ h=>l3 h)
  (fun i=>Fin.cases (fun _ f _ _=>mG (not_succ_le_zero i.1 f))
   (fun j=>Fin.cases (fun _ g _=>mG (not_succ_le_zero j.1 g))
    fun k f g=>u.af i j k (kW f)
     (kW g)))
 ag m φ ψ h₁ h₂:=let d:∀a,φ a≠0:=fun a c=>by have:=h₁ a a;rw[c] at this;cases this
  let e:∀a,ψ a≠0:=fun a c=>d a (mD (c▸(h₂ a).1) (mx _))
  u.ag m
   ⟨fun a=>(φ a).pred (d a),fun _ _ h=>kW (by
    rw[mn,mn];exact φ.monotone h)⟩
   ⟨fun a=>(ψ a).pred (e a),fun _ _ h=>kW (by
    rw[mn,mn];exact ψ.monotone h)⟩
   (fun a c=>by
    have:=h₁ a c;rw[<-mn (φ a) (d a),<-mn (φ c) (d c)] at this;exact this)
   (fun a=>⟨kW (by have l:=(h₂ a).1;rwa[<-mn (φ a) (d a),<-mn (ψ a) (e a)] at l),by
    have:=(h₂ a).2;rw[<-mn (φ a) (d a),<-mn (ψ a) (e a)] at this;exact this⟩)
 aj w8 xV α φ ψ h₁ h₂:=by
  have d:∀a,φ a≠0:=fun a c=>by have:=h₁ a a;rw[c] at this;cases this
  have e:∀a,ψ a≠0:=fun a c=>d a (mD (c▸(h₂ a).1) (mx _))
  exact u.aj w8 xV α ⟨fun a=>(φ a).pred (d a),fun a b h=>kW (by
   rw[mn,mn];exact φ.monotone h)⟩
   ⟨fun a=>(ψ a).pred (e a),fun a b h=>kW (by
    rw[mn,mn];exact ψ.monotone h)⟩
   (fun a c=>by have:=h₁ a c;rw[<-mn (φ a) (d a),<-mn (φ c) (d c)] at this;exact this)
   (fun a=>⟨kW (by have l:=(h₂ a).1;rwa[<-mn (φ a) (d a),<-mn (ψ a) (e a)] at l),by have:=(h₂ a).2;rw[<-mn (φ a) (d a),<-mn (ψ a) (e a)] at this;exact this⟩)
instance gq (X:mP):IsIso (mg (aq X) (ba X)):=⟨
  {app:=fun _=>ml fun u=>⟨cW u,bb (y0 fun _=>rfl)
    (y0 fun _=>y0 fun _=>rfl)
    fun _ _ _ e _=>mG (l3 (e 0 0))⟩
   naturality:=fun⟨wB⟩ ⟨wC⟩ l=>kQ _ _ fun u=>mw (by
    refine bb (y0 fun i=>by cases i using Fin.cases<;>rfl)
     (y0 fun i=>y0 fun j=>by cases i using Fin.cases<;>cases j using Fin.cases<;>rfl)
     fun m b h e r=>(show ∀(z B A C:Fin (m+1) →o _) p1 q1 p2 q2,z=A->B=C->u.ag m z B p1 q1=u.ag m A C p2 q2 by
      rintro _ _ _ _ _ _ _ _ rfl rfl;rfl) _ _ _ _ _ _ _ _
      (ka (fun a=>by
       have f:b a≠0:=fun c=>by have:=e a a;rw[c] at this;cases this
       obtain⟨k,g⟩:=eq_succ_of_ne_zero f;refine l8 ?_
       have q:mt l.unop (b a)≠0:=by rw[g];exact l5 _
       refine zZ ?_ (mn (mt l.unop (b a)) q).symm
       have t:(b a).pred f=k:=l8 ((mn _ f).trans g);exact(mR (fun j=>(j7 l.unop j).succ) t).trans (by rw[g];rfl)))
      (ka (fun a=>by
       have f:h a≠0:=fun c=>by{have p:b a=0:=mD (c▸(r a).1) (mx _);have:=e a a;rw[p] at this;cases this}
       obtain⟨k,g⟩:=eq_succ_of_ne_zero f;refine l8 ?_
       have q:mt l.unop (h a)≠0:=by rw[g];exact l5 _
       refine zZ ?_ (mn (mt l.unop (h a)) q).symm
       have t:(h a).pred f=k:=l8 ((mn _ f).trans g);exact(mR (fun j=>(j7 l.unop j).succ) t).trans (by rw[g];rfl))))},kc (fun⟨n⟩=>fun s=>by
     induction n using lr with|_ d=>
     have x:s.1.ab 0=false:=mR (fun w=>w.ab 0) s.2;have v:∀j,s.1.aa 0 j=false:=fun j=>k9 fun c=>l3 (kk (av s.1 c) x)
     exact mw (bb (n:=d+1) (y0 fun i=>Fin.cases x.symm (fun _=>rfl) i) (y0 fun i=>Fin.cases (y0 fun j=>(v j).symm) (fun i=>y0 fun j=>Fin.cases (((s.1.ad i.succ 0).trans (v i.succ)).symm) (fun _=>rfl) j) i) fun m b h e r=>by
      change s.1.ag m _ _ _ _=s.1.ag m b h _ _;congr 1
      · exact ka (fun a=>mn (b a) fun c=>by
        have p:(cW ((aq X).δ 0 s.1)).aa (b a) (b a)=true:=e a a;exact l3 (kk (zQ (cW ((aq X).δ 0 s.1)).aa c c) p))
      · exact ka (fun a=>mn (h a) fun c=>by
        have p:(cW ((aq X).δ 0 s.1)).aa (b a) (b a)=true:=e a a;have y:b a=0:=mD (c▸(r a).1) (mx _);exact l3 (kk (zQ (cW ((aq X).δ 0 s.1)).aa y y) p)))),kc (fun _ _=>by
     exact bb rfl rfl fun _ _ _ _ _=>rfl)⟩
def bq{n:ℕ}(β:Fin (n+1) →o Fin 2):⦋n+1⦌⟶⦋n+1⦌:=k3 ⟨Fin.cases 0 fun i=>if β i=0 then 0 else i.succ,Fin.cases (fun _ _=>mx _) fun i=>Fin.cases (fun h=>mG (not_succ_le_zero i.1 h)) fun j c=>by
 dsimp;by_cases a:β i=0<;>by_cases b:β j=0
 · simp[a,b]
 · rw[zM a,zN b];exact mx _
 · exact mG (a (mD (b▸β.monotone (kW c)) (mx _)))
 · rw[zN a,zN b];exact c⟩
def fi(X:mP):mH (aq X) (aF X)⊗Δ[1]⟶mH (aq X) (aF X) where
 app _:=ml fun⟨s,b⟩=>⟨(aq X).map (bq (j7 (mN b))).op
  s.1,s.2⟩
 naturality:=fun⟨m⟩ ⟨n⟩ θ=>kQ _ _ fun⟨s,b⟩=>mw (by
  induction m using lr with|_ d=>
  induction n using lr with|_ e=>
  refine(kL ((aq X).map_comp _ _).symm s.1).trans (zZ ?_ (kL ((aq X).map_comp _ _) s.1))
  rw[<-op_comp,<-op_comp];exact mR (fun f:⦋e+1⦌⟶⦋d+1⦌=>(aq X).map f.op s.1) (kb (fun j=>by
   cases j using Fin.cases with
   | zero=>rfl
   | succ i=>
    let c:=(j7 (mN b));let a:=θ.unop.toOrderHom;change(j7 (mt θ.unop)) (if c (a i)=0 then 0 else i.succ)=if c (a i)=0 then (0:Fin (d+2)) else (a i).succ
    by_cases h:c (a i)=0
    · rw[zM h,zM h];rfl
    · rw[zN h,zN h];rfl)))
lemma gH(X:mP): ι₀≫fi X=mF (ij (aF X)):=kc (fun⟨n⟩=>fun s=>mw (by
  induction n using lr with|_ d=>
  have a:(aq X).map (k7 ⦋0⦌ ⦋d+1⦌ 0).op s.1=aF X:=s.2;refine zZ ?_ (mR ((aq X).map (k7 ⦋d+1⦌ ⦋0⦌ 0).op) a)
  refine zZ ?_ (kL ((aq X).map_comp _ _) s.1)
  rw[<-op_comp];exact mR (fun f:⦋d+1⦌⟶⦋d+1⦌=>(aq X).map f.op s.1) (kb (fun j=>Fin.cases rfl (fun _=>rfl) j))))
lemma gU(X:mP): ι₁≫fi X=𝟙 _:=kc (fun⟨n⟩=>fun s=>mw (by
  induction n using lr with|_ d=>
  change(aq X).map (bq _).op s.1=s.1;exact(mR (fun f:⦋d+1⦌⟶⦋d+1⦌=>(aq X).map f.op s.1) (kb (fun j=>by
   cases j using Fin.cases with
   | zero=>rfl
   | succ i=>exact(zN (l5 (0:Fin 1):(1:Fin 2)≠0):(if(1:Fin 2)=0 then (0:Fin (d+2)) else i.succ)=i.succ)))).trans (kL ((aq X).map_id (op ⦋d+1⦌)) s.1)))
lemma cb(X:mP):lb (mH (aq X) (aF X)):=cr _ (fi X)
  (gH X) (gU X)
def a7{X:mP}{n:ℕ}(u:au X n)(x:X _⦋n⦌):au X (n+1) where
 ab:=Fin.cases true u.ab
 aa:=Fin.cases (Fin.cases true fun _=>false)
  (fun i=>Fin.cases false (u.aa i))
 ac i:=by cases i using Fin.cases with|zero=>rfl|succ j=>exact u.ac j
 ad:=Fin.cases (Fin.cases rfl fun _=>rfl)
  (fun i=>Fin.cases rfl fun j=>u.ad i j)
 ae:=Fin.cases
  (Fin.cases (Fin.cases (fun _ _=>rfl) fun _ _ h=>l3 h)
   fun _ _ h=>l3 h)
  (fun i=>Fin.cases (fun _ h=>l3 h)
   (fun j=>Fin.cases (fun _ h=>l3 h) fun k=>u.ae i j k))
 af:=Fin.cases
  (Fin.cases (fun _ _ _ _=>rfl)
   fun j=>Fin.cases (fun _ h _=>mG (not_succ_le_zero j.1 h)) fun _ _ _ h=>l3 h)
  (fun i=>Fin.cases (fun _ h _ _=>mG (not_succ_le_zero i.1 h))
   (fun j=>Fin.cases (fun _ h _=>mG (not_succ_le_zero j.1 h))
    fun k z A=>u.af i j k (kW z)
     (kW A)))
 ag m φ ψ h₁ h₂:=if e:φ 0=0 then
  have d:∀a,ψ a≠0:=fun a c=>by
   have C:φ a=0:=by
    have:=h₁ 0 a;rw[e] at this;cases h:φ a using Fin.cases
    · rfl
    · rw[h] at this;cases this
   have:=(h₂ a).2;rw[C,c] at this;cases this
  X.map (zD (k3 ⟨fun a=>(ψ a).pred (d a),fun _ _ h=>kW (by rw[mn,mn];exact ψ.monotone h)⟩:
   ⦋m⦌⟶⦋n⦌)) x
  else
   have b:∀a,φ a≠0:=fun a c=>e (mD (c▸φ.monotone (mx a)) (mx _));have d:∀a,ψ a≠0:=fun a c=>b a (mD (c▸(h₂ a).1) (mx _))
   u.ag m
    ⟨fun a=>(φ a).pred (b a),fun _ _ h=>kW (by
     rw[mn,mn];exact φ.monotone h)⟩
    ⟨fun a=>(ψ a).pred (d a),fun _ _ h=>kW (by
     rw[mn,mn];exact ψ.monotone h)⟩
    (fun a c=>by
     have:=h₁ a c;rw[<-mn (φ a) (b a),<-mn (φ c) (b c)] at this;exact this)
    (fun a=>⟨kW (by have B:=(h₂ a).1;rwa[<-mn (φ a) (b a),<-mn (ψ a) (d a)] at B),by
     have:=(h₂ a).2;rw[<-mn (φ a) (b a),<-mn (ψ a) (d a)] at this;exact this⟩)
 aj w8 xV α φ ψ h₁ h₂:=by
  by_cases e:φ 0=0
  · have p:φ (α.toOrderHom 0)=0:=by
     have:=h₁ 0 (α.toOrderHom 0);rw[e] at this;cases h:φ (α.toOrderHom 0) using Fin.cases with
     | zero=>rfl
     | succ _=>rw[h] at this;exact l3 this
    rw[zO (show(φ.comp α.toOrderHom) 0=0 from p),zO e];dsimp only;have q:∀a,ψ a≠0:=fun a c=>by
     have y:φ a=0:=mD (c▸(h₂ a).1) (mx _);have:=(h₂ a).2;have r:Fin.cases (motive:=fun _=>Fin (n+2)->Bool) (fun i=>Fin.cases true (fun _=>false) i) (fun i j=>Fin.cases false (u.aa i) j) (φ a) (ψ a)=false:=this;rw[y,c] at r;cases r
    let D:⦋xV⦌⟶⦋n⦌:=k3 ⟨fun a=>(ψ a).pred (q a),fun g l h=>kW (by
     rw[mn _ (q g),mn _ (q l)];exact ψ.monotone h)⟩
    refine(mR (fun f:⦋w8⦌⟶⦋n⦌=>X.map f.op x) (show _=α≫D from kb (fun _=>mT rfl))).trans ?_
    rw[op_comp,X.map_comp];rfl
  · have p:φ (α.toOrderHom 0)≠0:=fun c=>e (mD (c▸φ.monotone (mx _)) (mx _))
    rw[zP (show(φ.comp α.toOrderHom) 0≠0 from p),zP e];have b:∀a,φ a≠0:=fun a c=>e (mD (c▸φ.monotone (mx a)) (mx _));have d:∀a,ψ a≠0:=fun a c=>b a (mD (c▸(h₂ a).1) (mx _))
    refine((show ∀(s v t w:Fin (w8+1) →o Fin (n+1)) p1 q1 p2 q2,s=t->v=w->u.ag w8 s v p1 q1=u.ag w8 t w p2 q2 by
     rintro _ _ _ _ _ _ _ _ rfl rfl;rfl) _ _ _ _ _ _ _ _
     (ka (fun _=>mT rfl))
     (ka (fun _=>mT rfl))).trans (u.aj w8 xV α
      ⟨fun a=>(φ a).pred (b a),fun g l h=>kW (by
       rw[mn (φ g) (b g),mn (φ l) (b l)];exact φ.monotone h)⟩
      ⟨fun a=>(ψ a).pred (d a),fun g l h=>kW (by
       rw[mn (ψ g) (d g),mn (ψ l) (d l)];exact ψ.monotone h)⟩
      _ _)
lemma cJ{X:mP}{n:ℕ}(s:au X (n+1))(f:s.ab 0=true)(q:s.aa 0 1=false):s=a7 ((aq X).δ 0 s) (s.ag n (aG 0) ⟨Fin.succ,fun _ _ h=>kT h⟩ (fun _ _=>(s.ac 0).trans f) (fun a=>⟨mx _,k9 fun c=>l3 ((s.af 0 1 a.succ (mx _) (kT (mx a)) c).symm.trans q)⟩)):=by
 have k:∀a:Fin (n+1),s.aa 0 a.succ=false:=fun a=>k9 fun c=>l3 ((s.af 0 1 a.succ (mx _) (kT (mx a)) c).symm.trans q);refine bb (n:=n+1) (y0 fun i=>Fin.cases f (fun _=>rfl) i) (y0 fun i=>Fin.cases (y0 fun j=>Fin.cases ((s.ac 0).trans f) k j) (fun i=>y0 fun j=>Fin.cases ((s.ad i.succ 0).trans (k i)) (fun _=>rfl) j) i) fun m b d r p=>?_
 dsimp only[a7];by_cases g:b 0=0
 · rw[zO g];have o:∀a,b a=0:=fun a=>by
    have:=r 0 a;rw[g] at this;cases h:b a using Fin.cases with|zero=>rfl|succ _=>rw[h,k] at this;exact l3 this
   have e:∀a,d a≠0:=fun a c=>by{have:=(p a).2;rw[o a,c,s.ac,f] at this;cases this}
   symm;let t:⦋m⦌⟶⦋n⦌:=k3 ⟨fun a=>(d a).pred (e a),fun _ _ h=>kW (by rw[mn,mn];exact d.monotone h)⟩;refine(s.aj m n t (aG 0) ⟨Fin.succ,fun _ _ h=>kT h⟩ _ _).symm.trans ?_
   congr 1
   · exact ka (fun a=>(o a).symm)
   · exact ka (fun a=>mn (d a) (e a))
 · have l:∀a,b a≠0:=fun a c=>g (mD (c▸b.monotone (mx a)) (mx _))
   have e:∀a,d a≠0:=fun a c=>l a (mD (c▸(p a).1) (mx _));rw[zP g];dsimp only[aq];congr 1
   · exact ka (fun a=>(mn (b a) (l a)).symm)
   · exact ka (fun a=>(mn (d a) (e a)).symm)
def bS(X:mP):aq X⊗X⟶mH (aq X) (aF X) where
 app _:=ml fun⟨u,x⟩=>⟨a7 u x,bb (y0 fun _=>rfl)
  (y0 fun _=>y0 fun _=>rfl)
  fun _ _ _ _ D=>mG (l3 (D 0).2)⟩
 naturality _ _ θ:=kQ _ _ fun⟨u,x⟩=>mw (by
  exact bb (by funext i;cases i using Fin.cases<;>rfl) (by funext i j;cases i using Fin.cases<;>cases j using Fin.cases<;>rfl) fun m b d _ _=>by
   symm
   by_cases n:b 0=0
   · have r:((j9 (mt θ.unop)) b) 0=0:=by
      change(j7 (mt θ.unop)) (b 0)=0;rw[n];rfl
     refine(zO r).trans (zZ ?_ (zO n).symm)
     have l:∀a,d a≠0:=fun a c=>by
      have s:=‹ ∀a,b a≤d a∧_ › a;have C:b a=0:=mD (c▸s.1) (mx _);have t:Fin.cases (motive:=fun _=>Fin _->Bool) (fun i=>Fin.cases true (fun _=>false) i) (fun i j=>Fin.cases false (((aq X).map θ u).aa i) j) (b a) (d a)=false:=s.2
      rw[C,c] at t;cases t
     let E:⦋m⦌⟶_:=k3 ⟨fun a=>(d a).pred (l a),fun A B h=>kW (by
      rw[mn _ (l A),mn _ (l B)];exact d.monotone h)⟩
     refine(mR (fun f:⦋m⦌⟶_=>X.map f.op x) (show _=E≫θ.unop from kb (fun a=>by
      obtain⟨k,e⟩:=eq_succ_of_ne_zero (l a);refine l8 ?_
      have p:mt θ.unop (d a)≠0:=by rw[e];exact l5 _
      refine(mn (mt θ.unop (d a)) p).trans ?_
      have q:(d a).pred (l a)=k:=l8 ((mn _ (l a)).trans e);exact(by rw[e];rfl:mt θ.unop (d a)=(θ.unop.toOrderHom k).succ).trans (mR (fun j=>(θ.unop.toOrderHom j).succ) q.symm)))).trans ?_
     rw[op_comp,X.map_comp];rfl
   · have r:((j9 (mt θ.unop)) b) 0≠0:=by
      change(j7 (mt θ.unop)) (b 0)≠0;obtain⟨k,e⟩:=eq_succ_of_ne_zero n;rw[e];exact l5 _
     refine(zP r).trans (zZ ?_ (zP n).symm)
     refine(show ∀(v y w z:Fin (m+1) →o _) p1 q1 p2 q2,v=w->y=z->u.ag m v y p1 q1=u.ag m w z p2 q2 by
      rintro _ _ _ _ _ _ _ _ rfl rfl;rfl) _ _ _ _ _ _ _ _
      (ka (fun a=>by
       have g:b a≠0:=fun c=>n (mD (c▸b.monotone (mx a)) (mx _));obtain⟨k,e⟩:=eq_succ_of_ne_zero g;refine l8 ?_
       have p:mt θ.unop (b a)≠0:=by rw[e];exact l5 _
       refine(mn (mt θ.unop (b a)) p).trans ?_
       have q:(b a).pred g=k:=l8 ((mn _ g).trans e);exact(by rw[e];rfl:mt θ.unop (b a)=(θ.unop.toOrderHom k).succ).trans (mR (fun j=>(θ.unop.toOrderHom j).succ) q.symm)))
      (ka (fun a=>by
       have g:d a≠0:=fun c=>n (mD (zH (b.monotone (mx a)) (c▸( ‹ ∀a,b a≤d a∧_ › a).1)) (mx _));obtain⟨k,e⟩:=eq_succ_of_ne_zero g;refine l8 ?_
       have p:mt θ.unop (d a)≠0:=by rw[e];exact l5 _
       refine(mn (mt θ.unop (d a)) p).trans ?_
       have q:(d a).pred g=k:=l8 ((mn _ g).trans e);exact(by rw[e];rfl:mt θ.unop (d a)=(θ.unop.toOrderHom k).succ).trans (mR (fun j=>(θ.unop.toOrderHom j).succ) q.symm))))
def jj(X:mP):mH (aq X) (aF X)⟶bU X where
 app _:=ml fun s=>have d:s.1.ab 0=true:=mR (fun w=>w.ab 0) s.2
  {al:=fun i=>s.1.aa 0 i.succ
   an:=fun _ _ g h=>s.1.af 0 _ _ (mx _) (kT g) h
   ah:=fun m b c=>s.1.ag m (aG 0)
    ⟨fun a=>(b a).succ,fun _ _ h=>kT (b.monotone h)⟩
    (fun _ _=>(s.1.ac 0).trans d)
    (fun a=>⟨mx _,c a⟩)
   am:=fun e f j b c=>s.1.aj e f j (aG 0)
    ⟨fun a=>(b a).succ,fun _ _ h=>kT (b.monotone h)⟩
    (fun _ _=>(s.1.ac 0).trans d) (fun a=>⟨mx _,c a⟩)}
 naturality _ _ _:=kQ _ _ fun _=>by exact aN rfl fun _ _ _ _=>rfl
def fM(X:mP):mP where
 obj n:={p:au X (n.unop.len+1)×
  au X (n.unop.len+1) //
  p.1.ab 0=true∧p.2.ab 0=true∧(aq X).δ 0 p.1=(aq X).δ 0 p.2}
 map θ:=ml fun z=>⟨((aq X).map (mt θ.unop).op z.1.1,(aq X).map (mt θ.unop).op z.1.2),z.2.1,z.2.2.1,by
  have k:lF 0≫mt θ.unop=θ.unop≫lF 0:=kb (fun _=>rfl)
  have e:∀s,(aq X).δ 0 ((aq X).map (mt θ.unop).op s)=(aq X).map θ ((aq X).δ 0 s):=fun s=>(kL ((aq X).map_comp (mt θ.unop).op (lF 0).op).symm s).trans (by
   rw[<-op_comp,k,op_comp];exact kL ((aq X).map_comp _ _) s)
  exact(e z.1.1).trans ((mR ((aq X).map θ) z.2.2.2).trans (e z.1.2).symm)⟩
 map_id:=fun⟨n⟩=>kQ _ _ fun⟨⟨s₁,s₂⟩,_,_,_⟩=>by
  induction n using lr with|_ d=>
  have i:mt (𝟙 ⦋d⦌)=𝟙 ⦋d+1⦌:=kb (fun j=>by cases j using Fin.cases<;>rfl)
  exact mw (mQ (by change(aq X).map (mt (𝟙 ⦋d⦌)).op s₁=s₁;rw[i];rfl)
   (by change(aq X).map (mt (𝟙 ⦋d⦌)).op s₂=s₂;rw[i];rfl))
 map_comp:=fun{a b c} f g=>kQ _ _ fun⟨⟨s₁,s₂⟩,_,_,_⟩=>by
  have h:mt (g.unop≫f.unop)=mt g.unop≫mt f.unop:=kb (fun j=>by cases j using Fin.cases<;>rfl)
  exact mw (mQ (by change(aq X).map (mt (g.unop≫f.unop)).op s₁=_;rw[h];rfl)
   (by change(aq X).map (mt (g.unop≫f.unop)).op s₂=_;rw[h];rfl))
def fV{Q:mP}(y:(Q⊗Q) _⦋0⦌):y3 (kA (𝟙 Q) (𝟙 Q)) (mg (Q⊗Q) y)≅y3 (mg Q y.1) (mg Q y.2):=by
 let a:=iV Q Q y;let b:=mg Q y.1;let d:=mg Q y.2;have e:mg (Q⊗Q) y=a.hom≫(b⊗ₘ d):=rfl
 exact
  {hom:=pullback.lift
    (mq _ _≫a.hom≫kC _ _)
    (mq _ _≫a.hom≫kD _ _) (by
     have c:=(z5 (f:=kA (𝟙 Q) (𝟙 Q)) (g:=mg (Q⊗Q) y))=≫kC Q Q;have h:=(z5 (f:=kA (𝟙 Q) (𝟙 Q)) (g:=mg (Q⊗Q) y))=≫kD Q Q;rw[e] at c h;simp only[z1,lift_fst,lift_snd,Category.comp_id,tensorHom_fst,tensorHom_snd] at c h;exact kk c h)
   inv:=pullback.lift (mo b d≫b)
    (kA (mo b d)
     (mq b d)≫a.inv)
    (kt _ _
     (by simp[e,b]) (by simp[e,b,d,z5]))
   hom_inv_id:=pullback.hom_ext
    (by
     have c:=(z5 (f:=kA (𝟙 Q) (𝟙 Q)) (g:=mg (Q⊗Q) y))=≫kC Q Q;refine(ma _ _ _).trans ((mR (_≫·) (lJ _ _ _)).trans (kk (ma _ _ _) ((mR (·≫b) (lJ _ _ _)).trans ?_)))
     rw[lU];rw[z1,lift_fst,lV] at c;refine(zZ ?_ c.symm)
     rw[e];simp only[z1,tensorHom_fst])
    (by
     refine(ma _ _ _).trans ((mR (_≫·) (lK _ _ _)).trans ?_)
     rw[lU];apply(cancel_mono a.hom).mp;refine(ma _ _ a.hom).trans ((mR (_≫·) ((ma _ a.inv a.hom).trans ((mR (_≫·) a.inv_hom_id).trans (lV _)))).trans ?_)
     exact kt _ _ ((ma _ _ _).trans ((mR (_≫·) (lift_fst _ _)).trans (lJ _ _ _))) ((ma _ _ _).trans ((mR (_≫·) (lift_snd _ _)).trans (lK _ _ _))))
   inv_hom_id:=pullback.hom_ext
    (by
     refine(ma _ _ _).trans ((mR (_≫·) (lJ _ _ _)).trans (zZ ?_ (lU _).symm))
     refine kk (ma _ _ _) ((mR (·≫_) (kk (ma _ _ _) ((mR (·≫a.hom) (lK _ _ _)).trans ((ma _ _ _).trans ((mR (_≫·) a.inv_hom_id).trans (lV _)))))).trans (lift_fst _ _)))
    (by
     refine(ma _ _ _).trans ((mR (_≫·) (lK _ _ _)).trans (zZ ?_ (lU _).symm))
     refine kk (ma _ _ _) ((mR (·≫_) (kk (ma _ _ _) ((mR (·≫a.hom) (lK _ _ _)).trans ((ma _ _ _).trans ((mR (_≫·) a.inv_hom_id).trans (lV _)))))).trans (lift_snd _ _)))}
def jN(X:mP):y3 (mg (aq X) (aF X)) (mg (aq X) (aF X))≅fM X:=by
 let p:=mg (aq X) (aF X)
 have b:∀{n:ℕ} (s:au X (n+1)),s.ab 0=true->(aq X).map (k7 ⦋0⦌ ⦋n+1⦌ 0).op s=aF X:=fun s a=>bb (y0 fun _=>a) (y0 fun _=>y0 fun _=>(s.ac 0).trans a) fun _ _ _ _ d=>mG (by
  have:=(d 0).2;change s.aa 0 0=false at this;rw[s.ac,a] at this;cases this)
 let h:y3 p p⟶fM X:=
  {app:=fun n=>ml fun z=>⟨(((mo p p).app n z).1,((mq p p).app n z).1),mR (fun w=>w.ab 0) ((mo p p).app n z).2,mR (fun w=>w.ab 0) ((mq p p).app n z).2,(kd (z5 (f:=p) (g:=p)) n) z⟩
   naturality:=fun _ _ c=>kQ _ _ fun z=>mw (mQ
    (mR z6 (kL ((mo p p).naturality c) z))
    (mR z6 (kL ((mq p p).naturality c) z)))}
 let e:fM X⟶y3 p p:=pullback.lift
  {app:=fun _=>ml fun z=>⟨z.1.1,b z.1.1 z.2.1⟩
   naturality:=fun _ _ _=>kQ _ _ fun _=>by exact mw rfl}
    {app:=fun _=>ml fun z=>⟨z.1.2,b z.1.2 z.2.2.1⟩
     naturality:=fun _ _ _=>kQ _ _ fun _=>by exact mw rfl}
    (kc (fun _ z=>z.2.2.2))
 exact
  {hom:=h
   inv:=e
   hom_inv_id:=pullback.hom_ext
    (kc (fun n z=>by
     rw[z1,lJ];rfl))
    (kc (fun n z=>by
     rw[z1,lK];rfl))
   inv_hom_id:=kc (fun n z=>mw (mQ
    (mR (fun w:(mH _ _).obj n=>w.1)
     ((kd (lJ _ _ _) n) z))
    (mR (fun w:(mH _ _).obj n=>w.1)
     ((kd (lK _ _ _) n) z))))}
def fa(X:mP):(fM X).Subcomplex where
 obj _:={z|z.1.1.aa 0 1=false}
 map θ z hz:=k9 fun c=>l3
  ((z.1.1.af 0 1 (θ.unop.toOrderHom 0).succ (mx _)
   (kT (mx _)) c).symm.trans hz)
def a5(X:mP):(fM X).Subcomplex where
 obj _:={z|z.1.2.aa 0 1=true->z.1.1.aa 0 1=true}
 map θ z hz h2:=by rcases z with⟨⟨s₁,s₂⟩,hs1,xT,hsd⟩;let z:(fM X).obj _:=⟨(s₁,s₂),hs1,xT,hsd⟩;change z.1.2.aa 0 (θ.unop.toOrderHom 0).succ=true at h2;change z.1.1.aa 0 (θ.unop.toOrderHom 0).succ=true;have a:z.1.2.aa 0 1=true:=z.1.2.af 0 1 (θ.unop.toOrderHom 0).succ (mx _) (kT (mx _)) h2;have b:z.1.2.aa 1 (θ.unop.toOrderHom 0).succ=true:=z.1.2.ae _ 0 _ ((z.1.2.ad 1 0).trans a) h2;have c:z.1.1.aa 1 (θ.unop.toOrderHom 0).succ=true:=(mR (fun u=>u.aa 0 (θ.unop.toOrderHom 0)) z.2.2.2).trans b;exact z.1.1.ae 0 1 _ (hz a) c
lemma i7{n:ℕ}(k:Fin (n+2)):mt (lF k)=lF k.succ:=kb (fun j=>by
  cases j using Fin.cases with
  | zero=>rfl
  | succ i=>
   refine mT ?_
   change(k.succAbove i).1+1=(k.succ.succAbove i.succ).1;by_cases h:i.castSucc<k
   · rw[kF k i h,kF k.succ i.succ (Fin.succ_lt_succ_iff.mpr h)];rfl
   · have a:=zJ h
     rw[kG k i a,kG k.succ i.succ (kT a)];rfl)
lemma i3{n:ℕ}(k:Fin (n+1)):mt (lG k)=lG k.succ:=kb (fun j=>by
  cases j using Fin.cases with
  | zero=>rfl
  | succ i=>
   refine mT ?_
   change(k.predAbove i).1+1=(k.succ.predAbove i.succ).1;by_cases h:i≤k.castSucc
   · rw[kI k i h,kI k.succ i.succ (kT h)];rfl
   · have a:=lt_of_not_ge h
     rw[kH k i a,kH k.succ i.succ (Fin.succ_lt_succ_iff.mpr a)];have b:1≤ i.1:=Nat.one_le_of_lt (mi (mz _) a);change i.1-1+1=i.1+1-1;omega)
lemma gZ{X:mP}{n:ℕ}(k:Fin (n+1))(z:(a5 X:mP) _⦋n⦌):((a5 X:mP).σ k z).1.1.1=(aq X).σ k.succ z.1.1.1:=by
 change(aq X).map (mt (lG k)).op z.1.1.1=_;rw[i3];rfl
lemma gY{X:mP}{n:ℕ}(k:Fin (n+1))(z:(a5 X:mP) _⦋n⦌):((a5 X:mP).σ k z).1.1.2=(aq X).σ k.succ z.1.1.2:=by
 change(aq X).map (mt (lG k)).op z.1.1.2=_;rw[i3];rfl
lemma et{X:mP}{n:ℕ}(k:Fin (n+2))(z:(a5 X:mP) _⦋n+1⦌):((a5 X:mP).δ k z).1.1.1=(aq X).δ k.succ z.1.1.1:=by
 change(aq X).map (mt (lF k)).op z.1.1.1=_;rw[i7];rfl
lemma dh{X:mP}{n:ℕ}(k:Fin (n+2))(z:(a5 X:mP) _⦋n+1⦌):((a5 X:mP).δ k z).1.1.2=(aq X).δ k.succ z.1.1.2:=by
 change(aq X).map (mt (lF k)).op z.1.1.2=_;rw[i7];rfl
def aB{X:mP}{n:ℕ}(s:au X (n+1))(j:ℕ):Prop:=∀(m:ℕ) (b c d:Fin (m+1) →o Fin (n+2)) x9 xA xB xC,s.aa 0 (b 0)=true->s.aa 0 (c 0)=true->(∀a:Fin (m+1),(d a).1<j->b a=c a)->s.ag m b d x9 xB=s.ag m c d xA xC
def bE(X:mP):(a5 X:mP).Subcomplex where
 obj _:={z|z.1.1.2.aa 0 1=true->aB z.1.1.1 0∧aB z.1.1.2 0}
 map θ z0 hz h2:=by
  rcases z0 with⟨⟨⟨s₁,s₂⟩,hs1,xT,hsd⟩,hzb⟩;let z:(a5 X:mP).obj _:=⟨⟨(s₁,s₂),hs1,xT,hsd⟩,hzb⟩;let c:=(j7 (mt θ.unop));have n:z.1.1.2.aa 0 (θ.unop.toOrderHom 0).succ=true:=h2;have o:z.1.1.2.aa 0 1=true:=z.1.1.2.af 0 1 (θ.unop.toOrderHom 0).succ (mx _) (kT (mx _)) n;obtain⟨p,q⟩:=hz o;exact⟨fun m f g b k l d e i j _=>p m (c.comp f) (c.comp g) (c.comp b)
   (fun x y=>k x y) (fun x y=>l x y)
   (fun a=>⟨c.monotone (d a).1,(d a).2⟩) (fun a=>⟨c.monotone (e a).1,(e a).2⟩)
   i j fun _ h=>by omega,fun m f g b k l d e i j _=>q m (c.comp f) (c.comp g) (c.comp b)
    (fun x y=>k x y) (fun x y=>l x y)
    (fun a=>⟨c.monotone (d a).1,(d a).2⟩) (fun a=>⟨c.monotone (e a).1,(e a).2⟩)
    i j fun _ h=>by omega⟩
def dD(X:mP):(fa X:mP)≅mH (aq X) (aF X)⊗X where
 hom:=
  {app:=fun _=>ml fun z=>(⟨z.1.1.2,bb (y0 fun _=>z.1.2.2.1)
    (y0 fun _=>y0 fun _=>(z.1.1.2.ac 0).trans z.1.2.2.1)
    fun _ _ _ _ i=>mG (by
     have:=(i 0).2;change z.1.1.2.aa 0 0=false at this;rw[z.1.1.2.ac,z.1.2.2.1] at this;cases this)⟩,z.1.1.1.ag _ (aG 0) ⟨Fin.succ,fun _ _ h=>kT h⟩
     (fun _ _=>(z.1.1.1.ac 0).trans z.1.2.1)
     (fun a=>⟨mx _,k9 fun c=>l3
      ((z.1.1.1.af 0 1 a.succ (mx _)
       (kT (mx a)) c).symm.trans z.2)⟩))
   naturality:=fun⟨m⟩ ⟨n⟩ g=>kQ _ _ fun⟨⟨⟨s₁,b⟩,hs1,xT,hsd⟩,hzv⟩=>by
    induction m using lr with|_ k=>
    induction n using lr with|_ l=>
    exact mQ (mw rfl) (s₁.aj l k g.unop (aG 0) ⟨Fin.succ,fun _ _ h=>kT h⟩ (fun _ _=>(s₁.ac 0).trans hs1) (fun a=>⟨mx _,k9 fun c=>l3 ((s₁.af 0 1 a.succ (mx _) (kT (mx a)) c).symm.trans hzv)⟩))}
 inv:=
  {app:=fun _=>ml fun⟨b,e⟩=>⟨⟨(a7 ((aq X).δ 0 b.1) e,b.1),rfl,mR (fun w=>w.ab 0) b.2,bb rfl rfl fun _ _ _ _ _=>rfl⟩,rfl⟩
   naturality:=fun _ _ g=>kQ _ _ fun⟨b,e⟩=>mw
    (mw (mQ
     (by
      have o:=kL ((bS X).naturality g) (((aq X).δ 0 b.1,e):(aq X⊗X).obj _);have j:(aq X).δ 0 ((aq X).map (mt g.unop).op b.1)=(aq X).map g ((aq X).δ 0 b.1):=kL ((mg _ (aF X)).naturality g) b;exact(mR (fun w=>a7 w (X.map g e)) j).trans (mR z6 o))
     rfl))}
 hom_inv_id:=kc (fun⟨n⟩=>fun z=>by
  induction n using lr with|_ d=>
  refine mw (mw (mQ ?_ rfl))
  exact(mR (fun w=>a7 w _) z.1.2.2.2.symm).trans (cJ z.1.1.1 z.1.2.1 z.2).symm)
 inv_hom_id:=kc (fun⟨n⟩=>fun⟨_,e⟩=>by
  induction n using lr with|_ d=>
  refine mQ rfl ?_
  change X.map _ e=e;exact(mR (fun f:⦋d⦌⟶⦋d⦌=>X.map f.op e) (kb (fun _=>rfl))).trans (kL (X.map_id _) e))
def gX(X:mP):((fa X ⊓ a5 X:(fM X).Subcomplex):mP)≅(aq X⊗X)⊗X where
 hom:=
  {app:=fun _=>ml fun z=>have j:z.1.1.1.aa 0 1=false:=z.2.1
    have e:z.1.1.2.aa 0 1=false:=k9 fun c=>l3 (kk (z.2.2 c) j)
    (((aq X).δ 0 z.1.1.2,z.1.1.2.ag _ (aG 0) ⟨Fin.succ,fun _ _ h=>kT h⟩
     (fun _ _=>(z.1.1.2.ac 0).trans z.1.2.2.1)
     (fun a=>⟨mx _,k9 fun c=>l3
      ((z.1.1.2.af 0 1 a.succ (mx _)
       (kT (mx a)) c).symm.trans e)⟩)),z.1.1.1.ag _ (aG 0) ⟨Fin.succ,fun _ _ h=>kT h⟩
      (fun _ _=>(z.1.1.1.ac 0).trans z.1.2.1)
      (fun a=>⟨mx _,k9 fun c=>l3
       ((z.1.1.1.af 0 1 a.succ (mx _)
        (kT (mx a)) c).symm.trans j)⟩))
   naturality:=fun⟨m⟩ ⟨n⟩ b=>kQ _ _ fun⟨⟨⟨s₁,s₂⟩,hs1,xT,_⟩,hz⟩=>by
    induction m using lr with|_ g=>
    induction n using lr with|_ i=>
    exact mQ (mQ (by
     have p:lF 0≫mt b.unop=b.unop≫lF 0:=kb (fun _=>rfl);have k:=(kL ((aq X).map_comp (mt b.unop).op (lF 0).op).symm s₂);rw[<-op_comp,p,op_comp,(aq X).map_comp] at k;exact k)
     (s₂.aj i g b.unop (aG 0)
      ⟨Fin.succ,fun _ _ h=>kT h⟩
      (fun _ _=>(s₂.ac 0).trans xT) _))
     (s₁.aj i g b.unop (aG 0)
      ⟨Fin.succ,fun _ _ h=>kT h⟩
      (fun _ _=>(s₁.ac 0).trans hs1) _)}
 inv:=
  {app:=fun _=>ml fun⟨⟨u,wE⟩,wN⟩=>⟨⟨(a7 u wN,a7 u wE),rfl,rfl,rfl⟩,⟨rfl,fun c=>l3 c⟩⟩
   naturality:=fun _ _ b=>kQ _ _ fun⟨⟨u,wE⟩,wN⟩=>by
    have l:=mR z6 (kL ((bS X).naturality b) ((u,wN):(aq X⊗X).obj _));have o:=mR z6 (kL ((bS X).naturality b) ((u,wE):(aq X⊗X).obj _));exact mw (mw (mQ l o))}
 hom_inv_id:=kc (fun⟨n⟩=>fun z=>by
  induction n using lr with|_ d=>
  have e:z.1.1.2.aa 0 1=false:=k9 fun c=>l3 (kk (z.2.2 c) z.2.1);refine mw (mw (mQ ?_ (cJ z.1.1.2 z.1.2.2.1 e).symm))
  exact(mR (fun w=>a7 w _) z.1.2.2.2.symm).trans (cJ z.1.1.1 z.1.2.1 z.2.1).symm)
 inv_hom_id:=kc (fun⟨n⟩=>fun⟨⟨u,wE⟩,wN⟩=>by
  induction n using lr with|_ d=>
  exact mQ (mQ (bb rfl rfl fun _ _ _ _ _=>rfl) ((mR (fun f:⦋d⦌⟶⦋d⦌=>X.map f.op wE) (kb (fun _=>rfl))).trans (kL (X.map_id _) wE))) ((mR (fun f:⦋d⦌⟶⦋d⦌=>X.map f.op wN) (kb (fun _=>rfl))).trans (kL (X.map_id _) wN)))
lemma d6{Z:mP}(U V:Z.Subcomplex)(e:U ⊔ V= ⊤ ):mJ (lv (inf_le_left:U ⊓ V≤U)) (lv (inf_le_right:U ⊓ V≤V)) U.ι V.ι:=⟨⟨rfl⟩,⟨PushoutCocone.IsColimit.mk _
  (fun s=>
   {app:=fun n=>ml fun z=>let c:z∈U.obj n∨z∈V.obj n:=by change z∈(U ⊔ V).obj n;rw[e];trivial
     @dite _ (z∈U.obj n) (zX _)
      (fun a=>s.inl.app n ⟨z,a⟩) (fun a=>s.inr.app n ⟨z,c.resolve_left a⟩)
    naturality:=fun _ xV b=>kQ _ _ fun z=>by
     dsimp;have c:z∈U.obj _∨z∈V.obj _:=by change z∈(U ⊔ V).obj _;rw[e];trivial
     by_cases a:z∈U.obj _
     · have g:Z.map b z∈U.obj xV:=U.map b a
       rw[zO a,zO g];exact kL (s.inl.naturality b) ⟨z,a⟩
     · have f:=c.resolve_left a
       rw[zP a];by_cases d:Z.map b z∈U.obj xV
       · rw[zO d]
         exact((kd s.condition xV) ⟨Z.map b z,d,V.map b f⟩).trans (kL (s.inr.naturality b) ⟨z,f⟩)
       · rw[zP d];exact kL (s.inr.naturality b) ⟨z,f⟩})
  (fun s=>kc (fun _ u=>zO u.2))
  (fun s=>kc (fun n v=>by
   dsimp;by_cases a:(V.ι.app n) v∈U.obj n
   · rw[zO a]
     exact(kd s.condition n) ⟨v.1,a,v.2⟩
   · rw[zP a];rfl))
  (fun s w h i=>kc (fun n z=>by
   dsimp;by_cases a:z∈U.obj n
   · rw[zO a];exact(kd h n) ⟨z,a⟩
   · rw[zP a]
     have c:z∈U.obj n∨z∈V.obj n:=by change z∈(U ⊔ V).obj n;rw[e];trivial
     exact(kd i n) ⟨z,c.resolve_left a⟩))⟩⟩
def q3(X:mP):(bE X:mP).Subcomplex where
 obj _:={z|z.1.1.1.1=z.1.1.1.2}
 map t z h:=by rcases z with⟨⟨⟨⟨_,_⟩,_,_,_⟩,_⟩,_⟩;exact mR ((aq X).map (mt t.unop).op) h
lemma q4(X:mP):lb (q3 X:mP):=by
  let C:=aq X;let s0:=aF X;let V:=q3 X
  let v0:(V:mP) _⦋0⦌:=⟨⟨⟨⟨(C.σ 0 s0,C.σ 0 s0),rfl,rfl,rfl⟩,id⟩,fun _=>⟨fun _ _ _ _ _ _ p _ _ _ _=>mG (by cases (p 0).2),fun _ _ _ _ _ _ p _ _ _ _=>mG (by cases (p 0).2)⟩⟩,rfl⟩;have hm:∀{m} (b:(Δ[1]:mP) _⦋m⦌) (s:C _⦋m+1⦌),(s.aa 0 1=true->aB s 0)->(C.map (bq (j7 (mN b))).op s).aa 0 1=true->aB (C.map (bq (j7 (mN b))).op s) 0:=fun b s Z _ k ar a0 q D J p q2 c1 c2 _=>by
   let F:=(j7 (bq (j7 (mN b))));by_cases I:s.aa 0 1=true
   · exact Z I k (F.comp ar) (F.comp a0) (F.comp q) D J (fun x=>⟨F.monotone (p x).1,(p x).2⟩) (fun x=>⟨F.monotone (q2 x).1,(q2 x).2⟩) c1 c2 fun _ _=>by omega
   · have r0:∀j:Fin (k+1) →o _,s.aa 0 (F (j 0))=true->(∀x y,s.aa (F (j x)) (F (j y))=true)->∀x,F (j x)=0:=fun j c0 pp x=>by
      have hx:=s.ae 0 _ _ c0 (pp 0 x);cases g:j x using Fin.cases with|zero=>rfl|succ i=>
      rw[g] at hx;by_cases gb:(j7 (mN b)) i=0; · exact zM gb
      · exact mG (I (s.af 0 1 i.succ (mx _) (kT (mx i)) ((show F i.succ=i.succ from zN gb)▸hx)))
     exact bc s (ka (fun x=>(r0 ar c1 D x).trans (r0 a0 c2 J x).symm)) rfl
  let HV:(V:mP)⊗Δ[1]⟶(V:mP):=
   {app:=fun _=>ml fun⟨z,b⟩=>let s':=C.map (bq (j7 (mN b))).op z.1.1.1.1.1
     ⟨⟨⟨⟨(s',s'),z.1.1.1.2.1,z.1.1.1.2.1,rfl⟩,id⟩,fun h'=>⟨hm b _ (fun h=>(z.1.2 (z.2▸h)).1) h',hm b _ (fun h=>(z.1.2 (z.2▸h)).1) h'⟩⟩,rfl⟩
    naturality:=fun⟨m⟩ ⟨n⟩ t=>kQ _ _ fun⟨z,b⟩=>by
     induction m using lr with|_ M=>induction n using lr with|_ W=>
     have e:C.map (bq (j7 (mN (Δ[1].map t b)))).op (C.map (mt t.unop).op z.1.1.1.1.1)=C.map (mt t.unop).op (C.map (bq (j7 (mN b))).op z.1.1.1.1.1):=(kL (C.map_comp (mt t.unop).op (bq (j7 (mN (Δ[1].map t b)))).op).symm z.1.1.1.1.1).trans ((mR (fun f:⦋W+1⦌⟶⦋M+1⦌=>C.map f.op z.1.1.1.1.1) (show bq (j7 (mN (Δ[1].map t b)))≫mt t.unop=mt t.unop≫bq (j7 (mN b)) from kb (Fin.cases rfl fun i=>by
      let β:=(j7 (mN b)) (j7 t.unop i);change(j7 (mt t.unop)) (if β=0 then 0 else i.succ)=if β=0 then (0:Fin (M+2)) else (j7 t.unop i).succ;by_cases g:β=0<;>[rw[zM g,zM g];rw[zN g,zN g]]<;>rfl))).trans (kL (C.map_comp (bq (j7 (mN b))).op (mt t.unop).op) z.1.1.1.1.1))
     exact mw (mw (mw (mw (mQ e e))))}
  have bd:∀{d}{z w:(V:mP) _⦋d⦌},z.1.1.1.1.1=w.1.1.1.1.1->z=w:=fun{_ z w} e=>mw (mw (mw (mw (mQ e ((z.2.symm.trans e).trans w.2)))))
  refine cr v0 HV (kc (fun⟨n⟩=>fun z=>by
   induction n using lr with|_ d=>
   refine bd ((mR (fun f:⦋d+1⦌⟶⦋d+1⦌=>C.map f.op z.1.1.1.1.1) (show bq _=k7 ⦋d+1⦌ ⦋0⦌ 0≫k7 ⦋0⦌ ⦋d+1⦌ 0 from kb (Fin.cases rfl fun _=>rfl))).trans ?_)
   rw[op_comp,C.map_comp];exact mR (C.map (k7 ⦋d+1⦌ ⦋0⦌ 0).op) (show C.map (k7 ⦋0⦌ ⦋d+1⦌ 0).op z.1.1.1.1.1=s0 from bb (y0 fun _=>z.1.1.1.2.1) (y0 fun _=>y0 fun _=>(z.1.1.1.1.1.ac 0).trans z.1.1.1.2.1)
    fun _ _ _ _ q=>mG (by cases kk ((z.1.1.1.1.1.ac 0).trans z.1.1.1.2.1) (q 0).2))))
   (kc (fun⟨n⟩=>fun z=>by
    induction n using lr with|_ d=>
    exact bd ((mR (fun f:⦋d+1⦌⟶⦋d+1⦌=>C.map f.op z.1.1.1.1.1) (show bq _=𝟙 ⦋d+1⦌ from kb (Fin.cases rfl fun _=>rfl))).trans (kL (C.map_id (op ⦋d+1⦌)) z.1.1.1.1.1))))
lemma fz(X:mP):lb (bE X:mP):=by
 let C:=aq X;let s0:=aF X;let K:mP:=bE X;have dl:∀{d m}{a b:C _⦋d+1⦌},C.δ 0 a=C.δ 0 b->∀{j l:Fin (m+1) →o Fin (d+2)} D p J q2,(∀x,j x≠0)->a.ag m j l D p=b.ag m j l J q2:=fun{d m a b} L {j l} D p J q2 xE=>by
  have E:∀x,l x≠0:=fun x c=>xE x (mD (c▸(p x).1) (mx _));let r (u:Fin (m+1) →o Fin (d+2)) (O:∀x,u x≠0):Fin (m+1) →o Fin (d+1):=⟨fun x=>(u x).pred (O x),fun _ _ h=>kW (by simpa[succ_pred] using u.monotone h)⟩;have T:∀u O,(j9 (lF (0:Fin (d+2)))) (r u O)=u:=fun u O=>ka (fun x=>mn _ (O x));have bs:∀x y,(C.δ 0 a).aa (r j xE x) (r j xE y)=true:=fun x y=>(zQ a.aa (mn _ (xE x)) (mn _ (xE y))).trans (D x y);have S:∀x,r j xE x≤r l E x∧(C.δ 0 a).aa (r j xE x) (r l E x)=false:=fun x=>⟨kW (show((j x).pred (xE x)).succ≤((l x).pred (E x)).succ by rw[mn,mn];exact(p x).1),(zQ a.aa (mn _ (xE x)) (mn _ (E x))).trans (p x).2⟩
  have bL:∀x y,(C.δ 0 b).aa (r j xE x) (r j xE y)=true:=fun x y=>(zQ b.aa (mn _ (xE x)) (mn _ (xE y))).trans (J x y);have ai:∀x,r j xE x≤r l E x∧(C.δ 0 b).aa (r j xE x) (r l E x)=false:=fun x=>⟨(S x).1,(zQ b.aa (mn _ (xE x)) (mn _ (E x))).trans (q2 x).2⟩;exact(@bc _ _ m a ((j9 (lF (0:Fin (d+2)))) (r j xE)) ((j9 (lF (0:Fin (d+2)))) (r l E)) j l bs (fun x=>⟨kT (S x).1,(S x).2⟩) D p (T j xE) (T l E)).symm.trans (((show ∀(u v:C _⦋d⦌),u=v->∀pa qa pb qb,u.ag m (r j xE) (r l E) pa qa=v.ag m (r j xE) (r l E) pb qb by rintro _ _ rfl _ _ _ _;rfl) _ _ L bs S bL ai).trans (@bc _ _ m b ((j9 (lF (0:Fin (d+2)))) (r j xE)) ((j9 (lF (0:Fin (d+2)))) (r l E)) j l bL (fun x=>⟨kT (ai x).1,(ai x).2⟩) J q2 (T j xE) (T l E)))
 let U:K.Subcomplex:=
  {obj:=fun _=>{z|z.1.1.1.2.aa 0 1=false}
   map:=fun t z hz=>k9 fun c=>by cases (z.1.1.1.2.af 0 1 (j7 t.unop 0).succ (mx _) (kT (mx _)) c).symm.trans hz}
 let V:=q3 X
 have b3:U ⊔ V= ⊤:=top_unique fun⟨n⟩ z _=>by
  induction n using lr with|_ d=>
  cases N:z.1.1.1.2.aa 0 1; · exact mX N
  · right;let B:=z.1.1.1.1;let H:=z.1.1.1.2;have I:=z.1.2 N;obtain⟨i1,i2⟩:=z.2 N;have L:=z.1.1.2.2.2;have h0:∀(s:C _⦋d+1⦌),s.aa 0 1=true->∀a:Fin (d+1),s.aa 0 a.succ=s.aa 1 a.succ:=fun s Z a=>by
     cases g1:s.aa 0 a.succ<;>cases g2:s.aa 1 a.succ<;>first|rfl|cases kk (s.ae 0 1 _ Z g2) g1|cases kk (s.ae 1 0 _ ((s.ad 1 0).trans Z) g1) g2
    have a2:∀a:Fin (d+1),B.aa 0 a.succ=H.aa 0 a.succ:=fun a=>(h0 B I a).trans ((mR (fun u=>u.aa 0 a) L).trans (h0 H N a).symm);have G:B.aa=H.aa:=y0 (Fin.cases (y0 (Fin.cases (((B.ac 0).trans z.1.1.2.1).trans ((H.ac 0).trans z.1.1.2.2.1).symm) a2)) fun a=>y0 (Fin.cases ((B.ad _ 0).trans ((a2 a).trans (H.ad 0 _))) fun b=>mR (fun u=>u.aa a b) L));refine bb (y0 fun a=>kk (B.ac a) ((mR (fun f=>f a a) G).trans (H.ac a))) G fun m j l D p=>?_
    by_cases Q:B.aa 0 (j 0)=true
    · have R:∀a,(1:Fin (d+2))≤l a∧B.aa 1 (l a)=false:=fun a=>by
       have b0:=B.ae 0 _ _ Q (D 0 a);exact⟨Nat.one_le_iff_ne_zero.mpr (fun c=>by have:=(p a).2;rw[show l a=0 from mT c,B.ad,b0] at this;cases this),k9 fun c=>by cases kk (B.ae _ 1 _ (B.ae _ 0 _ ((B.ad _ _).trans b0) I) c) (p a).2⟩
      have ak:=(B.ac 1).trans (av B ((B.ad 1 0).trans I));exact(i1 m j (aG 1) l D (fun _ _=>ak) p R Q I fun _ _=>by omega).trans ((dl L (fun _ _=>ak) R (fun _ _=>G▸ak) (fun a=>⟨(R a).1,G▸(R a).2⟩) fun _=>l5 (0:Fin (d+1))).trans (i2 m j (aG 1) l (fun a c=>G▸D a c) _ (fun a=>⟨(p a).1,G▸(p a).2⟩) _ (G▸Q) N fun _ _=>by omega).symm)
    · exact dl L D p (fun x y=>G▸D x y) (fun x=>⟨(p x).1,G▸(p x).2⟩) fun a c=>Q (c▸D a 0)
 let Y:(U:mP)≅mH C s0⊗X:=
  {hom:=({app:=fun _=>ml fun z=>⟨⟨(z.1.1.1.1.2,z.1.1.1.1.1),z.1.1.1.2.2.1,z.1.1.1.2.1,z.1.1.1.2.2.2.symm⟩,z.2⟩,naturality:=fun _ _ _=>rfl}:(U:mP)⟶(fa X:mP))≫(dD X).hom
   inv:=(dD X).inv≫{app:=fun _=>ml fun z=>⟨⟨⟨⟨(z.1.1.2,z.1.1.1),z.1.2.2.1,z.1.2.1,z.1.2.2.2.symm⟩,fun c=>by cases kk c z.2⟩,fun c=>by cases kk c z.2⟩,z.2⟩,naturality:=fun _ _ _=>rfl}
   hom_inv_id:=by rw[z1,<-z1 (dD X).hom,Iso.hom_inv_id,lU];rfl
   inv_hom_id:=by rw[z1,<-z1 _ _ (dD X).hom];exact(dD X).inv_hom_id}
 let P:((U ⊓ V:K.Subcomplex):mP)≅C⊗X:=
  {hom:=
    {app:=(fun _=>ml fun z=>(C.δ 0 z.1.1.1.1.2,z.1.1.1.1.2.ag _ (aG 0) ⟨Fin.succ,fun _ _=>kT⟩ (fun _ _=>(z.1.1.1.1.2.ac 0).trans z.1.1.1.2.2.1) fun a=>⟨mx _,k9 fun c=>by cases (z.1.1.1.1.2.af 0 1 a.succ (mx _) (kT (mx a)) c).symm.trans z.2.1⟩))
     naturality:=fun⟨m⟩ ⟨n⟩ t=>kQ _ _ fun z=>by
      induction m using lr with|_ M=>induction n using lr with|_ W=>
      exact mQ ((kL (C.map_comp (mt t.unop).op (lF 0).op).symm z.1.1.1.1.2).trans ((mR (fun f:⦋W⦌⟶⦋M+1⦌=>C.map f.op z.1.1.1.1.2) (kb (fun _=>rfl))).trans (kL (C.map_comp (lF 0).op t) _))) (z.1.1.1.1.2.aj W M t.unop (aG 0) ⟨Fin.succ,fun _ _=>kT⟩ (fun _ _=>(z.1.1.1.1.2.ac 0).trans z.1.1.1.2.2.1) _)}
   inv:=
    {app:=fun _=>ml fun⟨u,x⟩=>⟨⟨⟨⟨(a7 u x,a7 u x),rfl,rfl,rfl⟩,id⟩,l3⟩,rfl,rfl⟩
     naturality:=fun _ _ t=>kQ _ _ fun⟨u,x⟩=>by
      have e:=mR z6 (kL ((bS X).naturality t) ((u,x):(C⊗X).obj _));exact mw (mw (mw (mw (mQ e e))))}
   hom_inv_id:=kc (fun⟨n⟩=>fun z=>by
    induction n using lr with|_ d=>
    have e:=(cJ z.1.1.1.1.2 z.1.1.1.2.2.1 z.2.1).symm;exact mw (mw (mw (mw (mQ (e.trans z.2.2.symm) e)))))
   inv_hom_id:=kc (fun⟨n⟩=>fun⟨_,x⟩=>by
    induction n using lr with|_ d=>
    exact mQ (bb rfl rfl fun _ _ _ _ _=>rfl) ((mR (fun f:⦋d⦌⟶⦋d⦌=>X.map f.op x) (kb (fun _=>rfl))).trans (kL (X.map_id _) x)))}
 have a1:∀{A:mP},lb A->lo (snd A X):=fun{A} hA=>by{have:IsIso (snd (Δ[0]:mP) X):=⟨lift (lp X) (𝟙 X),kt _ _ (kX _ _) (by simp),by simp⟩;exact aZ (b7 hA (bm X)) (aO (snd (Δ[0]:mP) X))}
 have:IsIso Y.hom:=Iso.isIso_hom Y;have:IsIso P.hom:=Iso.isIso_hom P;have b2:lo (lv (inf_le_left:U ⊓ V≤U)):=bh (aZ (aO Y.hom) (a1 (cb X))) ((show lv (inf_le_left:U ⊓ V≤U)≫Y.hom≫snd _ X=P.hom≫snd _ X from rfl).symm▸aZ (aO P.hom) (a1 (bZ X)))
 exact(aR (bk (d6 U V b3) b2)).mp (q4 X)
def aH{X:mP}{d:ℕ}(s:au X (d+1)):ℕ:=Finset.sup (lz fun i:Fin (d+2)=>s.aa 0 i=true) Fin.val
lemma bt{X:mP}{d:ℕ}(s:au X (d+1))(h0:s.ab 0=true)(i:Fin (d+2)):s.aa 0 i=true↔i.1≤aH s:=by
 refine⟨fun a=>Finset.le_sup (f:=Fin.val) (la ⟨l9 i,a⟩),fun a=>?_⟩
 have c:(lz fun k:Fin (d+2)=>s.aa 0 k=true).Nonempty:=⟨0,la ⟨l9 0,(s.ac 0).trans h0⟩⟩;obtain⟨k,e,b⟩:=Finset.exists_mem_eq_sup _ c Fin.val;exact s.af 0 i k (mx i) (show i.1≤k.1 by change aH s=k.1 at b;omega)
  (lm e).2
lemma cG{X:mP}{d:ℕ}(z:(a5 X:mP) _⦋d⦌)(c:z.1.1.2.aa 0 1=true):aH z.1.1.1=aH z.1.1.2:=by
 have g:=z.2 c;have f:∀i:Fin (d+2),z.1.1.1.aa 0 i=z.1.1.2.aa 0 i:=Fin.cases (((z.1.1.1.ac 0).trans z.1.2.1).trans ((z.1.1.2.ac 0).trans z.1.2.2.1).symm) fun a=>by
  have b:∀(s:au X (d+1)),s.aa 0 1=true->s.aa 0 a.succ=s.aa 1 a.succ:=fun s e=>by
   cases u:s.aa 0 a.succ<;>cases v:s.aa 1 a.succ
   · rfl
   · exact mG (l3 (kk (s.ae 0 1 _ e v) u))
   · exact mG (l3 (kk (s.ae 1 0 _ ((s.ad 1 0).trans e) u) v))
   · rfl
  exact(b _ g).trans ((mR (fun u=>u.aa 0 a) z.1.2.2.2).trans (b _ c).symm)
 simp only[aH,f]
lemma aQ{X:mP}{d:ℕ}(s:au X (d+1)){b wI:ℕ}(p:b≤wI)(h:aB s b):aB s wI:=fun m c e o j k l n f g i=>h m c e o j k l n f g fun a lt=>i a (by omega)
lemma c6{X:mP}{d:ℕ}(s:au X (d+1)):aB s (d+2):=fun m b w6 f g h i j _ _ c=>by
 have e:b=w6:=ka (fun a=>c a (f a).2);subst e;rfl
def bM{X:mP}{d:ℕ}(z:(a5 X:mP) _⦋d⦌):ℕ:=Finset.sup (@Finset.filter ℕ (fun j=>¬(aB z.1.1.1 j∧aB z.1.1.2 j))
 (fun _=>zX _) (Finset.range (d+2))) id
lemma bu{X:mP}{d:ℕ}(z:(a5 X:mP) _⦋d⦌)(A:z∉(bE X).obj (op ⦋d⦌)):z.1.1.2.aa 0 1=true∧1≤aH z.1.1.2∧aH z.1.1.2+1≤bM z∧bM z≤d+1∧¬(aB z.1.1.1 (bM z)∧aB z.1.1.2 (bM z))∧(∀j,bM z<j->aB z.1.1.1 j∧aB z.1.1.2 j):=by
 classical
 have t:z.1.1.2.aa 0 1=true:=by
  cases g:z.1.1.2.aa 0 1; · exact mG (A fun c=>l3 (kk g c))
  · rfl
 have E:¬(aB z.1.1.1 0∧aB z.1.1.2 0):=fun h=>A fun _=>h;have F:1≤aH z.1.1.2:=(bt z.1.1.2 z.1.2.2.1 1).mp t;have L:=cG z t
 have x:¬(aB z.1.1.1 (aH z.1.1.2+1)∧aB z.1.1.2 (aH z.1.1.2+1)):=fun⟨J,K⟩=>E ⟨fun m o p b i u l v e s _=>J m o p b i u l v e s fun a lt=>mG (by
  have r:=(l a).2;have q:z.1.1.1.aa 0 (b a)=true:=(bt z.1.1.1 z.1.2.1 (b a)).mpr (by omega)
  exact l3 (kk (z.1.1.1.ae _ 0 _ ((z.1.1.1.ad _ _).trans (z.1.1.1.ae 0 _ _ e (i 0 a))) q) r)),fun m o p b i u l v e s _=>K m o p b i u l v e s fun a lt=>mG (by
   have r:=(l a).2;have q:z.1.1.2.aa 0 (b a)=true:=(bt z.1.1.2 z.1.2.2.1 (b a)).mpr (by omega)
   exact l3 (kk (z.1.1.2.ae _ 0 _ ((z.1.1.2.ad _ _).trans (z.1.1.2.ae 0 _ _ e (i 0 a))) q) r))⟩
 have B:aH z.1.1.2+1<d+2:=by
  by_contra M
  exact x ⟨aQ _ (show d+2≤_ by omega) (c6 _),aQ _ (show d+2≤_ by omega) (c6 _)⟩
 let n:=fun j=>zX (¬(aB z.1.1.1 j∧aB z.1.1.2 j));let S:=@Finset.filter ℕ _ n (Finset.range (d+2));have w:aH z.1.1.2+1∈S:=(@mem_filter _ _ n _ _).mpr ⟨Finset.mem_range.mpr B,x⟩;obtain⟨k,I,D⟩:=Finset.exists_mem_eq_sup S ⟨_,w⟩ id;have C:bM z=k:=D;have y:=(@mem_filter _ _ n _ _).mp I;refine⟨t,F,Finset.le_sup (f:=id) w,by have:=Finset.mem_range.mp y.1;omega,C▸y.2,fun j N=>?_⟩
 by_cases G:j<d+2
 · by_contra H
   have:j≤bM z:=Finset.le_sup (f:=id) ((@mem_filter _ _ n _ _).mpr ⟨Finset.mem_range.mpr G,H⟩);omega
 · exact⟨aQ _ (show d+2≤_ by omega) (c6 _),aQ _ (show d+2≤_ by omega) (c6 _)⟩
lemma aY{n k:ℕ}(a:k≤n)(v:Fin (n+2)):((j7 (lG ⟨k,lN a⟩:⦋n+1⦌⟶⦋n⦌)) v).1=if v.1≤k then v.1 else v.1-1:=by
 change(predAbove (⟨k,lN a⟩:Fin (n+1)) v).1=_;by_cases h:v.1≤k
 · rw[zM h,kI _ _ (show v≤(⟨k,_⟩:Fin (n+1)).castSucc from h)];rfl
 · rw[zN h,kH _ _
   (show(⟨k,_⟩:Fin (n+1)).castSucc<v from Nat.lt_of_not_ge h),Fin.val_pred]
lemma bi{n k:ℕ}(a:k≤n+1)(v:Fin (n+1)):((j7 (lF ⟨k,lN a⟩:⦋n⦌⟶⦋n+1⦌)) v).1=if v.1<k then v.1 else v.1+1:=by
 change(succAbove (⟨k,lN a⟩:Fin (n+2)) v).1=_;by_cases h:v.1<k
 · rw[zM h,kF _ _ (show v.castSucc<⟨k,_⟩ from h)];rfl
 · rw[zN h,kG _ _
   (show(⟨k,_⟩:Fin (n+2))≤v.castSucc from Nat.le_of_not_lt h),val_succ]
def ew{d m:ℕ}(b c:ℕ)(yL:b+1≤c)(yK:c≤d+1)(φ ψ:Fin (m+1) →o Fin (d+3))(g:∀a,(ψ a).1≤c->((j7 (lG ⟨c,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ a)).1≤b):Fin (m+1) →o Fin (d+2):=⟨fun a=>if(ψ a).1≤c then (j7 (lG ⟨c,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ a)
  else ⟨b,Nat.lt_of_lt_of_le yL (le_succ_of_le yK)⟩,fun e f h=>by
   have k:(ψ e).1≤(ψ f).1:=ψ.monotone h;dsimp only;split_ifs with i j
   · exact(j8 (lG _)) (φ.monotone h)
   · exact g e i
   · omega
   · exact mU _⟩
lemma b9{d m b c:ℕ}{yL:b+1≤c}{yK:c≤d+1}{φ ψ:Fin (m+1) →o Fin (d+3)}{yM}(a:Fin (m+1)):ew b c yL yK φ ψ yM a=if(ψ a).1≤c then (j7 (lG ⟨c,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ a) else ⟨b,Nat.lt_of_lt_of_le yL (le_succ_of_le yK)⟩:=rfl
lemma eQ{X:mP}{d m:ℕ}{s:au X (d+1)}(h0:s.ab 0=true){b c:ℕ}(hb:b=aH s)(yK:c≤d+1){φ ψ:Fin (m+1) →o Fin (d+3)}(e:s.aa 0 ((j7 (lG ⟨c,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ 0))=true)(f:∀x y,s.aa ((j7 (lG ⟨c,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ x)) ((j7 (lG ⟨c,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ y))=true):∀a,(ψ a).1≤c->((j7 (lG ⟨c,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ a)).1≤b:=fun a _=>hb.symm▸(bt s h0 _).mp (s.ae 0 _ _ e (f 0 a))
lemma jP{X:mP}{d m:ℕ}{s:au X (d+1)}(h0:s.ab 0=true){b a:ℕ}(hb:b=aH s)(yL:b+1≤a)(yK:a≤d+1){φ ψ:Fin (m+1) →o Fin (d+3)}(e:s.aa 0 ((j7 (lG ⟨a,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ 0))=true)(h₁:∀x y,s.aa ((j7 (lG ⟨a,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ x)) ((j7 (lG ⟨a,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ y))=true):∀w9 w6,s.aa (ew b a yL yK φ ψ (eQ h0 hb yK e h₁) w9) (ew b a yL yK φ ψ (eQ h0 hb yK e h₁) w6)=true:=by
 have c:s.aa 0 ⟨b,Nat.lt_of_lt_of_le yL (le_succ_of_le yK)⟩=true:=(bt s h0 _).mpr (zA hb);intro w9 w6;change s.aa (if _ then _ else _) (if _ then _ else _)=true;split_ifs
 · exact h₁ w9 w6
 · exact s.ae _ 0 _ ((s.ad _ 0).trans (s.ae 0 _ _ e (h₁ 0 w9))) c
 · exact s.ae _ 0 _ ((s.ad _ 0).trans c) (s.ae 0 _ _ e (h₁ 0 w6))
 · exact s.ae _ 0 _ ((s.ad _ 0).trans c) c
lemma jQ{X:mP}{d m:ℕ}{s:au X (d+1)}(h0:s.ab 0=true){b e:ℕ}(hb:b=aH s)(yL:b+1≤e)(yK:e≤d+1){φ ψ:Fin (m+1) →o Fin (d+3)}(h:s.aa 0 ((j7 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ 0))=true)(h₁:∀x y,s.aa ((j7 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ x)) ((j7 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ y))=true)(h₂:∀a,φ a≤ψ a∧s.aa ((j7 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ a)) ((j7 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (ψ a))=false):∀a,ew b e yL yK φ ψ (eQ h0 hb yK h h₁) a≤((j9 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) ψ) a∧s.aa (ew b e yL yK φ ψ (eQ h0 hb yK h h₁) a) (((j9 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) ψ) a)=false:=by
 have k:s.aa 0 ⟨b,Nat.lt_of_lt_of_le yL (le_succ_of_le yK)⟩=true:=(bt s h0 _).mpr (zA hb);intro a;by_cases g:(ψ a).1≤e
 · have f:ew b e yL yK φ ψ (eQ h0 hb yK h h₁) a=(j7 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ a):=zM g;exact⟨f.symm▸(j8 (lG _)) (h₂ a).1,f.symm▸(h₂ a).2⟩
 · have f:ew b e yL yK φ ψ (eQ h0 hb yK h h₁) a=⟨b,Nat.lt_of_lt_of_le yL (le_succ_of_le yK)⟩:=zN g;have j:e≤((j7 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (ψ a)).1:=by{rw[aY yK];split_ifs<;>omega}
   refine⟨by
    rw[f];exact mc (mS (lt_of_lt_of_le yL j)),by
    rw[f];exact k9 fun c=>by
     have i:=(bt s h0 _).mp (s.ae 0 _ _ k c);rw[<-hb] at i;exact mW (zH j i) (Nat.not_le_of_gt yL)⟩
def bK{X:mP}{d:ℕ}(s:au X (d+1))(h0:s.ab 0=true)(b e:ℕ)(hb:b=aH s)(yL:b+1≤e)(yK:e≤d+1):au X (d+2) where
 ab i:=s.ab ((j7 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) i)
 aa i j:=s.aa
  ((j7 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) i)
  ((j7 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) j)
 ac i:=s.ac _
 ad i j:=s.ad _ _
 ae i j k:=s.ae _ _ _
 af i j k h1 h2:=s.af _ _ _
  ((j8 (lG _)) h1) ((j8 (lG _)) h2)
 ag m φ ψ h₁ h₂:=if f:s.aa 0
  ((j7 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ 0))=true then s.ag m (ew b e yL yK φ ψ (eQ h0 hb yK f h₁))
   ((j9 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) ψ)
   (jP h0 hb yL yK f h₁) (jQ h0 hb yL yK f h₁ h₂)
  else s.ag m
    ((j9 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) φ)
    ((j9 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) ψ)
    h₁ (fun a=>⟨(j8 (lG _)) (h₂ a).1,(h₂ a).2⟩)
 aj w8 xV α φ ψ h₁ h₂:=by
  by_cases f:s.aa 0
   ((j7 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ 0))=true
  · have g:s.aa 0 ((j7 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) ((φ.comp α.toOrderHom) 0))=true:=s.ae 0 _ _ f (h₁ 0 (α.toOrderHom 0));rw[zO g,zO f];exact(bc s (ka (fun _=>rfl)) (ka (fun _=>rfl))).trans (s.aj w8 xV α (ew b e yL yK φ ψ (eQ h0 hb yK f h₁)) ((j9 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) ψ) (jP h0 hb yL yK f h₁) (jQ h0 hb yL yK f h₁ h₂))
  · have g:¬s.aa 0 ((j7 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) ((φ.comp α.toOrderHom) 0))=true:=fun c=>f (s.ae 0 _ _ c (h₁ (α.toOrderHom 0) 0))
    rw[zP g,zP f];exact(bc s (ka (fun _=>rfl)) (ka (fun _=>rfl))).trans (s.aj w8 xV α ((j9 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) φ) ((j9 (lG ⟨e,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) ψ) h₁ (fun a=>⟨(j8 (lG _)) (h₂ a).1,(h₂ a).2⟩))
lemma bP{X:mP}{d m:ℕ}{s:au X (d+1)}{h0:s.ab 0=true}{b a:ℕ}{hb:b=aH s}{yL:b+1≤a}{yK:a≤d+1}{φ ψ:Fin (m+1) →o Fin (d+3)}{h₁ h₂}(c:s.aa 0 ((j7 (lG ⟨a,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ 0))=true):(bK s h0 b a hb yL yK).ag m φ ψ h₁ h₂=s.ag m (ew b a yL yK φ ψ (eQ h0 hb yK c h₁)) ((j9 (lG ⟨a,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) ψ) (jP h0 hb yL yK c h₁) (jQ h0 hb yL yK c h₁ h₂):=zO c
lemma dj{X:mP}{d m:ℕ}{s:au X (d+1)}{h0:s.ab 0=true}{b c:ℕ}{hb:b=aH s}{yL:b+1≤c}{yK:c≤d+1}{φ ψ:Fin (m+1) →o Fin (d+3)}{h₁ h₂}(e:¬s.aa 0 ((j7 (lG ⟨c,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) (φ 0))=true):(bK s h0 b c hb yL yK).ag m φ ψ h₁ h₂=s.ag m ((j9 (lG ⟨c,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) φ) ((j9 (lG ⟨c,lN yK⟩:⦋d+2⦌⟶⦋d+1⦌)) ψ) h₁ (fun a=>⟨(j8 (lG _)) (h₂ a).1,(h₂ a).2⟩):=zP e
lemma fq{X:mP}{n m:ℕ}(k:Fin (n+2))(t:au X (n+1))(f g:Fin (m+1) →o Fin (n+1)) p q:((aq X).δ k t).ag m f g p q=t.ag m ((j9 (lF k)) f) ((j9 (lF k)) g) p (fun a=>⟨(j8 (lF k)) (q a).1,(q a).2⟩):=rfl
lemma jE{X:mP}{n m:ℕ}(k:Fin (n+1))(t:au X n)(f g:Fin (m+1) →o Fin (n+2)) p q:((aq X).σ k t).ag m f g p q=t.ag m ((j9 (lG k)) f) ((j9 (lG k)) g) p (fun a=>⟨(j8 (lG k)) (q a).1,(q a).2⟩):=rfl
def cC{X:mP}{d:ℕ}(z:(a5 X:mP) _⦋d⦌)(O:z∉(bE X).obj (op ⦋d⦌)):(a5 X:mP) _⦋d+1⦌:=
 have f:=bu z O;have I:=cG z f.1;let G:=bK z.1.1.1 z.1.2.1 (aH z.1.1.2) (bM z) I.symm f.2.2.1 f.2.2.2.1;let H:=bK z.1.1.2 z.1.2.2.1 (aH z.1.1.2) (bM z) rfl f.2.2.1 f.2.2.2.1;have D:(j7 (lG ⟨bM z,by omega⟩:⦋d+2⦌⟶⦋d+1⦌)) 0=0:=rfl
 have M:(j7 (lG ⟨bM z,lN f.2.2.2.1⟩:⦋d+2⦌⟶⦋d+1⦌)) 1=1:=mT ((aY f.2.2.2.1 1).trans (zM (show 1≤bM z by omega)));have n:∀a:Fin (d+2),((j7 (lG ⟨bM z,lN f.2.2.2.1⟩:⦋d+2⦌⟶⦋d+1⦌)) a.succ)≠0:=fun a c=>by{have:=kk (aY f.2.2.2.1 a.succ) (mR Fin.val c);change(if a.1+1≤bM z then a.1+1 else a.1)=0 at this;split_ifs at this;omega}
 ⟨⟨(G,H),by change z.1.1.1.ab _=true;rw[D];exact z.1.2.1,by
  change z.1.1.2.ab _=true;rw[D];exact z.1.2.2.1,bb
  (y0 fun i=>by
   let e:=(j7 (lG ⟨bM z,lN f.2.2.2.1⟩:⦋d+2⦌⟶⦋d+1⦌));let k:=(e i.succ).pred (n i);change z.1.1.1.ab (e i.succ)=z.1.1.2.ab (e i.succ);rw[<-mn (e i.succ) (n i)];exact mR (fun u=>u.ab k) z.1.2.2.2)
  (y0 fun i=>y0 fun j=>by
   let e:=(j7 (lG ⟨bM z,lN f.2.2.2.1⟩:⦋d+2⦌⟶⦋d+1⦌));let Q:=(e i.succ).pred (n i);let R:=(e j.succ).pred (n j);change z.1.1.1.aa (e i.succ) (e j.succ)=z.1.1.2.aa (e i.succ) (e j.succ);rw[<-mn (e i.succ) (n i),<-mn (e j.succ) (n j)];exact mR (fun u=>u.aa Q R) z.1.2.2.2)
  fun m l L S T=>by
   let e:=(j7 (lG ⟨bM z,lN f.2.2.2.1⟩:⦋d+2⦌⟶⦋d+1⦌));let w:=n
   have F:∀(u v:Fin (m+1) →o Fin (d+2)) (g:∀a,u a≠0) (p:∀a,v a≠0) B r C q2,z.1.1.1.ag m u v B r=z.1.1.2.ag m u v C q2:=fun u v g p B r C q2=>by
    let s:Fin (m+1) →o Fin (d+1):=⟨fun a=>(u a).pred (g a),fun _ _ h=>kW (by simp only[succ_pred];exact u.monotone h)⟩
    let t:Fin (m+1) →o Fin (d+1):=⟨fun a=>(v a).pred (p a),fun _ _ h=>kW (by simp only[succ_pred];exact v.monotone h)⟩
    have N:((aq X).δ 0 z.1.1.1).ag m s t (fun x y=>show z.1.1.1.aa ((u x).pred (g x)).succ ((u y).pred (g y)).succ=true by rw[mn,mn];exact B x y)
     (fun x=>⟨kW (show((u x).pred (g x)).succ≤((v x).pred (p x)).succ by rw[mn,mn];exact(r x).1),show z.1.1.1.aa ((u x).pred (g x)).succ ((v x).pred (p x)).succ=false by rw[mn,mn];exact(r x).2⟩)=((aq X).δ 0 z.1.1.2).ag m s t
      (fun x y=>show z.1.1.2.aa ((u x).pred (g x)).succ ((u y).pred (g y)).succ=true by rw[mn,mn];exact C x y)
      (fun x=>⟨kW (show((u x).pred (g x)).succ≤((v x).pred (p x)).succ by rw[mn,mn];exact(q2 x).1),show z.1.1.2.aa ((u x).pred (g x)).succ ((v x).pred (p x)).succ=false by rw[mn,mn];exact(q2 x).2⟩):=(show ∀(a b:au X d)(_:a=b) pa qa pb qb,a.ag m s t pa qa=b.ag m s t pb qb by rintro _ _ rfl _ _ _ _;rfl) _ _ z.1.2.2.2 _ _ _ _
    have K:(j9 (lF (0:Fin (d+2)))) s=u:=ka (fun a=>mn _ (g a));have ev:(j9 (lF (0:Fin (d+2)))) t=v:=ka (fun a=>mn _ (p a))
    have P:∀wO wT wV vC wA wQ wP wR,wO=u->wT=v->wV=u->vC=v->z.1.1.1.ag m wO wT wA wQ=z.1.1.2.ag m wV vC wP wR->z.1.1.1.ag m u v B r=z.1.1.2.ag m u v C q2:=by{rintro _ _ _ _ _ _ _ _ rfl rfl rfl rfl h;exact h}
    exact P _ _ _ _ _ _ _ _ K ev K ev N
   have J:z.1.1.1.aa 0 (e (l 0).succ)=z.1.1.2.aa 0 (e (l 0).succ):=by{rw[Bool.eq_iff_iff,bt _ z.1.2.1,bt _ z.1.2.2.1,I]}
   let q:=(j7 (lF (0:Fin (d+3))));rw[fq,fq];dsimp only[G,H];by_cases A:z.1.1.1.aa 0 (e (q (l 0)))=true
   · have E:z.1.1.2.aa 0 (e (q (l 0)))=true:=(show q (l 0)=(l 0).succ from rfl)▸J▸A
     refine(bP A).trans (zZ ?_ (bP E).symm)
     exact F _ _ (fun a=>by
      rw[b9];split_ifs
      · exact w (l a)
      · exact fun c=>by have:=mR Fin.val c;change aH z.1.1.2=0 at this;omega)
      (fun a=>w (L a)) _ _ _ _
   · have E:¬z.1.1.2.aa 0 (e (q (l 0)))=true:=fun c=>A ((show q (l 0)=(l 0).succ from rfl)▸J.symm▸c)
     refine(dj A).trans (zZ ?_ (dj E).symm)
     exact F _ _ (fun a=>w (l a)) (fun a=>w (L a)) _ _ _ _⟩,fun _=>by change z.1.1.1.aa _ _=true;rw[D,M];exact z.2 f.1⟩
lemma bB{X:mP}{d:ℕ}(z:(a5 X:mP) _⦋d⦌)(n:z∉(bE X).obj (op ⦋d⦌)):(a5 X:mP).δ ⟨bM z,lN (bu z n).2.2.2.1⟩ (cC z n)=z:=by
 have p:=bu z n;have E:=cG z p.1;have x:∀(s:au X (d+1)) (w:s.ab 0=true) (t:aH z.1.1.2=aH s) (A:aB s (bM z+1)),(aq X).δ ⟨bM z+1,by omega⟩
  (bK s w (aH z.1.1.2) (bM z) t p.2.2.1 p.2.2.2.1)=s:=fun s w t A=>by
   have g:∀v:Fin (d+2),(j7 (lG ⟨bM z,by omega⟩:⦋d+2⦌⟶⦋d+1⦌))
    ((j7 (lF ⟨bM z+1,by omega⟩:⦋d+1⦌⟶⦋d+2⦌)) v)=v:=fun v=>mT (by rw[aY (by omega),bi (by omega)];split_ifs<;>omega)
   refine bb (y0 fun i=>mR s.ab (g i)) (y0 fun i=>y0 fun j=>zQ s.aa (g i) (g j)) fun m e h F B=>?_
   have r:∀(f:Fin (m+1) →o Fin (d+2)),((j9 (lG ⟨bM z,by omega⟩:⦋d+2⦌⟶⦋d+1⦌))
    ((j9 (lF ⟨bM z+1,by omega⟩:⦋d+1⦌⟶⦋d+2⦌)) f))=f:=fun f=>ka (fun a=>g (f a))
   let k:=(j7 (lF ⟨bM z+1,by omega⟩:⦋d+1⦌⟶⦋d+2⦌));let l:=(j7 (lG ⟨bM z,by omega⟩:⦋d+2⦌⟶⦋d+1⦌));rw[fq];by_cases u:s.aa 0 (e 0)=true
   · have q:s.aa 0 (l (k (e 0)))=true:=(g (e 0)).symm▸u;refine(bP q).trans ?_
     have D:∀a b,s.aa (e a) (e b)=true:=fun a b=>by{rw[<-g (e a),<-g (e b)];exact F a b}
     have y:∀a,e a≤h a∧s.aa (e a) (h a)=false:=fun a=>⟨(B a).1,by rw[<-g (e a),<-g (h a)];exact(B a).2⟩
     exact(A m _ e _ _ D _ (fun a=>⟨by change(e a).1≤(l (k (h a))).1;rw[g (h a)];exact(y a).1,by change s.aa (e a) (l (k (h a)))=false;rw[g (h a)];exact(y a).2⟩)
      (by
       rw[b9];split_ifs
       · change s.aa 0 (l (k (e 0)))=true;rwa[g (e 0)]
       · exact(bt s w _).mpr (zA t))
      u fun a C=>by
       rw[b9];have H:(h a).1<bM z+1:=by
        change(l (k (h a))).1<bM z+1 at C;rwa[g (h a)] at C
       have G:((k.comp h) a).1≤bM z:=by{change((j7 (lF ⟨bM z+1,_⟩:⦋d+1⦌⟶⦋d+2⦌)) (h a)).1≤bM z;rw[bi (by omega)];split_ifs<;>omega}
       rw[zM G];exact g (e a)).trans (bc s rfl (r h))
   · have q:¬s.aa 0 (l (k (e 0)))=true:=fun c=>u (g (e 0)▸c)
     refine(dj q).trans ?_
     exact bc s (r e) (r h)
 exact mw (mw (mQ ((et _ (cC z n)).trans (x z.1.1.1 z.1.2.1 E.symm (p.2.2.2.2.2 _ (lS _)).1)) ((dh _ (cC z n)).trans (x z.1.1.2 z.1.2.2.1 rfl (p.2.2.2.2.2 _ (lS _)).2))))
lemma db{X:mP}{d:ℕ}(z:(a5 X:mP) _⦋d⦌)(b:z∉(bE X).obj (op ⦋d⦌)):cC z b∉(bE X).obj (op ⦋d+1⦌)∧aH (cC z b).1.1.2=aH z.1.1.2∧bM (cC z b)=bM z:=by
 have c:=bu z b;have B:cC z b∉(bE X).obj (op ⦋d+1⦌):=fun S=>b (bB z b▸(bE X).map (lF ⟨bM z,by omega⟩).op S)
 have C:=bu (cC z b) B;have K:aH (cC z b).1.1.2=aH z.1.1.2:=by
  apply mD
  · obtain⟨k,q,T⟩:=Finset.exists_mem_eq_sup (lz fun i:Fin (d+3)=>(cC z b).1.1.2.aa 0 i=true) ⟨0,la ⟨l9 0,((cC z b).1.1.2.ac 0).trans (cC z b).1.2.2.1⟩⟩ Fin.val;change aH (cC z b).1.1.2=k.1 at T;have R:z.1.1.2.aa 0 ((j7 (lG ⟨bM z,by omega⟩:⦋d+2⦌⟶⦋d+1⦌)) k)=true:=(lm q).2;have D:=(bt z.1.1.2 z.1.2.2.1 _).mp R;rw[aY (by omega)] at D;split_ifs at D<;>omega
  · have j:aH z.1.1.2<d+2:=by have:=c.2.2.1;have:=c.2.2.2.1;omega
    have f:aH z.1.1.2<d+3:=Nat.lt_succ_of_lt j;have L:((j7 (lG ⟨bM z,lN c.2.2.2.1⟩:⦋d+2⦌⟶⦋d+1⦌)) ⟨aH z.1.1.2,f⟩)=⟨aH z.1.1.2,j⟩:=mT ((aY c.2.2.2.1 ⟨aH z.1.1.2,f⟩).trans (zM (show aH z.1.1.2≤bM z by have:=c.2.2.1;omega)));have q:(cC z b).1.1.2.aa 0 ⟨aH z.1.1.2,f⟩=true:=by{change z.1.1.2.aa 0 _=true;rw[L];exact(bt z.1.1.2 z.1.2.2.1 ⟨aH z.1.1.2,j⟩).mpr (mU _)}
    exact(bt (cC z b).1.1.2 (cC z b).1.2.2.1 ⟨aH z.1.1.2,f⟩).mp q
 have v:∀(s:au X (d+1)) (F:s.ab 0=true) (E:aH z.1.1.2=aH s),aB (bK s F (aH z.1.1.2) (bM z) E c.2.2.1 c.2.2.2.1) (bM z+1):=fun s F E m x y h H I r t l o p=>by
  refine(bP l).trans (zZ ?_ (bP o).symm)
  refine bc s (ka (fun a=>?_)) rfl
  rw[b9,b9];split_ifs with g
  · exact mR _ (p a (lN g))
  · rfl
 have J:¬(aB (cC z b).1.1.1 (bM z)∧aB (cC z b).1.1.2 (bM z)):=fun⟨V,W⟩=>by
  have yH:∀(w:au X (d+2)),aB w (bM z)->aB ((aq X).δ ⟨bM z+1,by omega⟩ w) (bM z):=fun w U m x y h H I r t l o p=>by
   let e:=(j7 (lF ⟨bM z+1,show bM z+1<d+3 by have:=c.2.2.2.1;omega⟩:⦋d+1⦌⟶⦋d+2⦌))
   exact U m (e.comp x) (e.comp y) (e.comp h) H I (fun a=>⟨e.monotone (r a).1,(r a).2⟩) (fun a=>⟨e.monotone (t a).1,(t a).2⟩) l o fun a lt=>mR e (p a (by
    have M:=bi (n:=d+1) (k:=bM z+1) (by have:=c.2.2.2.1;omega) (h a)
    change(e (h a)).1<bM z at lt;rw[M] at lt;split_ifs at lt<;>omega))
  have G:=bB z b;have N:(aq X).δ ⟨bM z+1,Nat.succ_lt_succ (lN c.2.2.2.1)⟩ (cC z b).1.1.1=z.1.1.1:=kk (et ⟨bM z,lN c.2.2.2.1⟩ (cC z b)) (mR (fun u=>u.1.1.1) G);have O:(aq X).δ ⟨bM z+1,Nat.succ_lt_succ (lN c.2.2.2.1)⟩ (cC z b).1.1.2=z.1.1.2:=kk (dh ⟨bM z,lN c.2.2.2.1⟩ (cC z b)) (mR (fun u=>u.1.1.2) G);exact c.2.2.2.2.1 ⟨N▸yH _ V,O▸yH _ W⟩
 refine⟨B,K,mD ?_ ?_⟩
 · by_contra P
   have A:bM z+1≤bM (cC z b):=Nat.succ_le_of_lt (Nat.lt_of_not_ge P);exact C.2.2.2.2.1 ⟨aQ _ A (v z.1.1.1 z.1.2.1 (cG z c.1).symm),aQ _ A (v z.1.1.2 z.1.2.2.1 rfl)⟩
 · by_contra Q;exact J (C.2.2.2.2.2 (bM z) (Nat.lt_of_not_ge Q))
lemma iN{X:mP}{d:ℕ}(z:(a5 X:mP) _⦋d⦌)(e:z∉(bE X).obj (op ⦋d⦌)):let u:=(a5 X:mP).δ ⟨bM z-1,by have h:=bu z e;have:=h.2.1;have:=h.2.2.1;have:=h.2.2.2.1;omega⟩ (cC z e)
 aB u.1.1.1 (bM z)∧aB u.1.1.2 (bM z):=by
 have hb:=bu z e;have j:(⟨bM z-1,by omega⟩:Fin (d+2)).succ=⟨bM z,by omega⟩:=mT (by change bM z-1+1=bM z;omega)
 have one:∀(s:au X (d+1)) (h0:s.ab 0=true) (c:aH z.1.1.2=aH s),aB ((aq X).δ ⟨bM z,by omega⟩
  (bK s h0 (aH z.1.1.2) (bM z) c hb.2.2.1 hb.2.2.2.1)) (bM z):=fun s h0 c m l o f y A B C v w x=>by
   let b:=(j7 (lF ⟨bM z,show bM z<d+3 by omega⟩:⦋d+1⦌⟶⦋d+2⦌));have p:b 0=0:=mT ((bi (n:=d+1) (k:=bM z) (by omega) 0).trans (zM (show 0<bM z by omega)));have i:(j7 (lG ⟨bM z,lN hb.2.2.2.1⟩:⦋d+2⦌⟶⦋d+1⦌)) (b 0)=0:=by rw[p];rfl
   have q:s.aa 0 ((j7 (lG ⟨bM z,lN hb.2.2.2.1⟩:⦋d+2⦌⟶⦋d+1⦌)) ((b.comp l) 0))=true:=(mR (s.aa · _) i.symm).trans v;have r:s.aa 0 ((j7 (lG ⟨bM z,lN hb.2.2.2.1⟩:⦋d+2⦌⟶⦋d+1⦌)) ((b.comp o) 0))=true:=(mR (s.aa · _) i.symm).trans w;rw[fq,fq];refine(bP (h0:=h0) (hb:=c) q).trans (zZ ?_ (bP (h0:=h0) (hb:=c) r).symm)
   refine bc s ?_ rfl
   exact ka (fun a=>by
    repeat rw[b9]
    split_ifs with g
    · have t:=bi (n:=d+1) (k:=bM z) (by omega) (f a)
      have:(f a).1<bM z:=by change(b (f a)).1≤bM z at g;rw[t] at g;split_ifs at g<;>omega
      exact mR (j7 (lG ⟨bM z,lN hb.2.2.2.1⟩:⦋d+2⦌⟶⦋d+1⦌)) (mR b (x a this))
    · rfl)
 exact⟨by rw[et,j];exact one z.1.1.1 z.1.2.1 (cG z hb.1).symm,by rw[dh,j];exact one z.1.1.2 z.1.2.2.1 rfl⟩
def gP{X:mP}:∀{d:ℕ},(a5 X:mP) _⦋d⦌->Prop
 | 0,_=>False
 | d'+1,z=>
  ∃(_:z∉(bE X).obj (op ⦋d'+1⦌)) (hjm:bM z≤d'+1)
  (yB:(a5 X:mP).δ ⟨bM z,lN hjm⟩ z∉(bE X).obj (op ⦋d'⦌)),cC ((a5 X:mP).δ ⟨bM z,lN hjm⟩ z) yB=z
lemma gg{d m:ℕ}(z:m<d+1)(f:⦋d+1⦌⟶⦋m⦌):∃(k:Fin (d+1)) (g:⦋d⦌⟶⦋m⦌),f=lG k≫g:=by
 have p:∃k:Fin (d+1),j7 f k.castSucc=j7 f k.succ:=by
  by_contra n
  have q:∀i:Fin (d+2),i.1≤(j7 f i).1:=fun⟨w,e⟩=>by
   induction w with
   | zero=>exact mz _
   | succ j ih=>
    have a:j7 f ⟨j,Nat.lt_of_succ_lt e⟩<j7 f ⟨j+1,e⟩:=mh ((j8 f) (mC j)) fun t=>n ⟨⟨j,Nat.succ_lt_succ_iff.mp e⟩,t⟩
    exact Nat.succ_le_of_lt (mi (ih (Nat.lt_of_succ_lt e)) a)
  have x:d+1≤(j7 f ⟨d+1,lS _⟩).1:=q ⟨d+1,lS _⟩;have y:(j7 f ⟨d+1,lS _⟩).1<m+1:=(j7 f ⟨d+1,lS _⟩).2;omega
 obtain⟨k,u⟩:=p;refine⟨k,lF k.succ≫f,kb (fun v=>?_)⟩
 change(j7 f) v=j7 f (k.succ.succAbove (k.predAbove v));by_cases h:v≤k.castSucc
 · rw[kI k v h];by_cases b:v=k.castSucc
   · subst b;have o:k.castSucc.castPred (lM k.castSucc_lt_last)=k:=rfl;rw[o,kF _ _ k.castSucc_lt_succ]
   · have l:=lM (mi h k.castSucc_lt_last);have a:(v.castPred l).castSucc<k.succ:=zI (mh h b) k.castSucc_lt_succ;rw[show k.succ.succAbove (v.castPred l)=(v.castPred l).castSucc from kF _ _ a];rfl
 · have a:k.castSucc<v:=lt_of_not_ge h;rw[kH k v a];by_cases b:v=k.succ
   · subst b;have r:k.succ.pred (l5 k)=k:=Fin.pred_succ k;rw[r,kF _ _ k.castSucc_lt_succ];exact u.symm
   · have s:k.succ≤(v.pred (Fin.ne_zero_of_lt a)).castSucc:=by
      change k.1+1≤v.1-1;have:k.1+1≤v.1:=a;have:v.1≠k.1+1:=fun c=>b (mT c);omega
     rw[kG _ _ s,mn]
lemma jf{X:mP}{d g:ℕ}(s:au X (g+1))(h0:s.ab 0=true)(c:⦋d+1⦌⟶⦋g+1⦌)(e:j7 c 0=0)(b:ℕ)(hb:b<d+2)(k:∀a:Fin (d+2),(j7 c a).1≤aH s->a.1≤b)(l:(j7 c ⟨b,hb⟩).1≤aH s):aH ((aq X).map c.op s)=b:=by
 have h:((aq X).map c.op s).ab 0=true:=by{change s.ab (j7 c 0)=true;rwa[e]}
 refine mD ?_ ((bt _ h ⟨b,hb⟩).mp (by
  change s.aa (j7 c 0) (j7 c ⟨b,hb⟩)=true;rw[e];exact(bt s h0 _).mpr l))
 obtain⟨a,m,j⟩:=Finset.exists_mem_eq_sup (lz fun i:Fin (d+2)=>((aq X).map c.op s).aa 0 i=true) ⟨0,la ⟨l9 0,(s.ac _).trans h⟩⟩ Fin.val;change aH _=a.1 at j;rw[j];have f:=(lm m).2;change s.aa (j7 c 0) (j7 c a)=true at f;rw[e] at f;exact k a ((bt s h0 _).mp f)
lemma iD{X:mP}{d:ℕ}(s:au X (d+2))(h0:s.ab 0=true)(r:Fin (d+3))(c:0<r.1):aH ((aq X).δ r s)=if r.1≤aH s then aH s-1 else aH s:=by
 have e:aH s<d+3:=lN (Finset.sup_le fun i _=>lO i.2);have:r.1<d+3:=r.2;refine jf s h0 (lF ⟨r.1,this⟩) (mT ((bi (by omega) 0).trans (zM c))) _ (by split_ifs<;>omega)
  (fun a b=>by rw[bi (by omega)] at b;split_ifs at b ⊢<;>omega)
  (by rw[bi (by omega)];dsimp;split_ifs<;>omega)
lemma jC{X:mP}{d:ℕ}(s:au X (d+1))(h0:s.ab 0=true)(r:Fin (d+2)):aH ((aq X).σ r s)=if r.1≤aH s then aH s+1 else aH s:=by
 have c:aH s<d+2:=lN (Finset.sup_le fun i _=>lO i.2);have:r.1<d+2:=r.2;refine jf s h0 (lG ⟨r.1,this⟩) (mT ((aY (by omega) 0).trans (zM (mz _)))) _ (by split_ifs<;>omega)
  (fun a b=>by rw[aY (by omega)] at b;split_ifs at b ⊢<;>omega)
  (by rw[aY (by omega)];dsimp;split_ifs<;>omega)
lemma i9{X:mP}{c d:ℕ}(s:au X (d+1))(b:⦋c+1⦌⟶⦋d+1⦌)(e:j7 b 0=0){vD f:ℕ}(r:∀v:Fin (c+2),(j7 b v).1<f->v.1<vD)(t:aB s f):aB ((aq X).map b.op s) vD:=fun m j k q u w g h l n o=>t m ((j9 b) j) ((j9 b) k) ((j9 b) q) u w
  (fun a=>⟨(j8 b) (g a).1,(g a).2⟩)
  (fun a=>⟨(j8 b) (h a).1,(h a).2⟩)
  (e▸l) (e▸n) fun i p=>mR (j7 b) (o i (r (q i) p))
lemma iT{X:mP}{d:ℕ}(s:au X (d+1))(r:Fin (d+2))(e:0<r.1)(j:ℕ)(_:j≠r.1+1):aB ((aq X).σ r s) j↔aB s (if r.1<j then j-1 else j):=by
 refine⟨fun b=>?_,fun b=>i9 s (lG r)
  (mT ((aY (by omega) 0).trans (zM (mz _))))
  (fun v a=>by rw[aY (by omega)] at a;split_ifs at a<;>omega) b⟩
 have c:(aq X).map (lF r.castSucc).op ((aq X).σ r s)=s:=kL (ky (X:=aq X) (i:=r)) s
 refine c▸i9 _ (lF r.castSucc) ?_ (fun v a=>by
  change((j7 (lF (⟨r.1,by have:=r.2;omega⟩:Fin (d+3)))) v).1<j at a
  rw[bi (by have:=r.2;omega)] at a;split_ifs at a ⊢<;>omega) b
 exact mT ((bi (by have:=r.2;omega) 0).trans (zM e))
lemma i5{X:mP}{h n:ℕ}(s:au X (n+1))(h0:s.ab 0=true)(d:⦋h+1⦌⟶⦋n+1⦌)(β:⦋h+2⦌⟶⦋n+2⦌)(q:j7 d 0=0){k e l f:ℕ}(A:k=aH ((aq X).map d.op s))(E:k+1≤e)(B:e≤h+1)(t:l=aH s)(F:l+1≤f)(C:f≤n+1)(b:∀v:Fin (h+3),j7 d ((j7 (lG ⟨e,by omega⟩)) v)=(j7 (lG ⟨f,by omega⟩)) (β.toOrderHom v))(u:∀v:Fin (h+3),(β.toOrderHom v).1≤f↔v.1≤e)(D:j7 d ⟨k,by change k<h+2;omega⟩=⟨l,by change l<n+2;omega⟩):bK ((aq X).map d.op s) (by change s.ab (j7 d 0)=true;rwa[q]) k e A E B=(aq X).map β.op (bK s h0 l f t F C):=bb (y0 fun i=>mR s.ab (b i))
  (y0 fun i=>y0 fun j=>zQ s.aa (b i) (b j))
  fun m φ ψ w p=>by
   have r:((aq X).map d.op s).aa 0 ((j7 (lG ⟨e,by omega⟩)) (φ 0))=s.aa 0 ((j7 (lG ⟨f,by omega⟩)) (β.toOrderHom (φ 0))):=by{change s.aa (j7 d 0) (j7 d ((j7 (lG ⟨e,_⟩)) (φ 0)))=_;rw[q,b]}
   by_cases o:((aq X).map d.op s).aa 0
    ((j7 (lG ⟨e,by omega⟩)) (φ 0))=true
   · have z:=kk r o;refine(bP (s:=(aq X).map d.op s) (φ:=φ) (ψ:=ψ) (h₁:=w) (h₂:=p) o).trans ((bc s (ka (fun a=>?_)) (ka (fun a=>b (ψ a)))).trans (bP (s:=s) (h0:=h0) (hb:=t) (φ:=(j9 β) φ) (ψ:=(j9 β) ψ) (h₁:=fun x y=>by have:=w x y;change s.aa (j7 d _) (j7 d _)=true at this;rwa[b,b] at this) (h₂:=fun a=>⟨(j8 β) (p a).1,by have:=(p a).2;change s.aa (j7 d _) (j7 d _)=false at this;rwa[b,b] at this⟩) z).symm)
     change(j7 d) (ew _ _ _ _ _ _ _ a)=ew _ _ _ _ _ _ _ a;rw[b9,b9];by_cases g:(ψ a).1≤e
     · rw[zM g,show(if(((j9 β) ψ) a).1≤f then _ else _)=_ from zM ((u (ψ a)).mpr g)];exact b (φ a)
     · rw[zN g,show(if(((j9 β) ψ) a).1≤f then _ else _)=_ from zN ((u (ψ a)).not.mpr g)];exact D
   · exact(dj o).trans ((bc s (ka (fun a=>b (φ a))) (ka (fun a=>b (ψ a)))).trans (dj (s:=s) (h0:=h0) (hb:=t) (φ:=(j9 β) φ) (ψ:=(j9 β) ψ) (h₁:=fun x y=>by have:=w x y;change s.aa (j7 d _) (j7 d _)=true at this;rwa[b,b] at this) (h₂:=fun a=>⟨(j8 β) (p a).1,by have:=(p a).2;change s.aa (j7 d _) (j7 d _)=false at this;rwa[b,b] at this⟩) fun c=>o (r.trans c)).symm)
lemma dK{X:mP}{d:ℕ}{s₁ s₂:au X (d+1)}(b:s₁=s₂){yZ x0 xX w4 x7 x8 x1 x2 x3 x4 x5 x6}(hb:xX=w4)(a:x7=x8):bK s₁ yZ xX x7 x1 x3 x5=bK s₂ x0 w4 x8 x2 x4 x6:=by
 subst b hb a;rfl
lemma gx{X:mP}{d:ℕ}(s:au X (d+1))(h0:s.ab 0=true){b jm:ℕ}(hb:b=aH s)(k:b+1≤jm)(h:jm≤d+1){j:ℕ}(p:j≤jm)(l:aB s j):aB (bK s h0 b jm hb k h) jm:=fun m n o q r t u v e f g=>by
  rw[bP e,bP f];refine l m _ _ _ _ _ _ _ ?_ ?_ fun i c=>?_
  · rw[b9];split_ifs;exacts[e,(bt s h0 _).mpr (zA hb)]
  · rw[b9];split_ifs;exacts[f,(bt s h0 _).mpr (zA hb)]
  rw[b9,b9];have a:(q i).1<jm:=by
   change((j7 (lG ⟨jm,_⟩)) (q i)).1<j at c;rw[aY (by omega)] at c;split_ifs at c<;>omega
  rw[zM (mS a),zM (mS a),g i a]
lemma g8{X:mP}{d:ℕ}(y:(a5 X:mP) _⦋d+1⦌)(c:y∉(bE X).obj (op ⦋d+1⦌))(r:ℕ)(I:bM y≤r)(J:r≤d+1):let u:=(a5 X:mP).δ ⟨r,by omega⟩ y
 let w:=(a5 X:mP).δ ⟨r+1,by omega⟩ (cC y c)
 aH u.1.1.2=aH y.1.1.2∧(∀(s:au X (d+2)) (b:s.ab 0=true) (g:aH y.1.1.2=aH s) (e:aH y.1.1.2=aH ((aq X).δ ⟨r+1,by omega⟩ s)),bK (d:=d) ((aq X).δ ⟨r+1,by omega⟩ s) b
  (aH y.1.1.2) (bM y) e (bu y c).2.2.1 (by omega)=(aq X).δ ⟨r+2,by omega⟩
   (bK s b (aH y.1.1.2) (bM y) g (bu y c).2.2.1
    (bu y c).2.2.2.1))∧(w∉(bE X).obj (op ⦋d+1⦌)->bM w=bM y->∃h:u∉(bE X).obj (op ⦋d⦌),cC u h=w):=by
 have a:=bu y c;have:=a.2.1;have:=a.2.2.1;have:=a.2.2.2.1;intro u w;have k:∀(s:au X (d+2))(b:s.ab 0=true),aH s=aH y.1.1.2->aH ((aq X).δ ⟨r+1,by omega⟩ s)=aH y.1.1.2:=fun s b F=>by{rw[iD s b ⟨r+1,by omega⟩ (by dsimp;omega),F,zN (by dsimp;omega)]}
 have l:aH u.1.1.2=aH y.1.1.2:=by{change aH ((a5 X:mP).δ ⟨r,by omega⟩ y).1.1.2=_;rw[dh];exact k y.1.1.2 y.1.2.2.1 rfl}
 have f:∀(s:au X (d+2))(b:s.ab 0=true)(g:aH y.1.1.2=aH s)(he:aH y.1.1.2=aH ((aq X).δ ⟨r+1,by omega⟩ s)),bK (d:=d) ((aq X).δ ⟨r+1,by omega⟩ s) b (aH y.1.1.2) (bM y) he
  a.2.2.1 (by omega)=(aq X).δ ⟨r+2,by omega⟩
   (bK s b (aH y.1.1.2) (bM y) g a.2.2.1 a.2.2.2.1):=fun s b g he=>i5 s b (lF ⟨r+1,by omega⟩)
   (lF ⟨r+2,by omega⟩)
   (mT ((bi (by omega) 0).trans (zM (succ_pos r)))) he a.2.2.1 (by omega)
   g a.2.2.1 a.2.2.2.1
   (fun v=>mT (by rw[bi (by omega),aY (by omega),aY (by omega),bi (by omega)];have:=v.2;split_ifs<;>omega))
   (fun v=>by rw[bi (by omega)];split_ifs<;>omega)
   (mT ((bi (by omega) _).trans (zM (show aH y.1.1.2<r+1 by omega))))
 refine⟨l,f,fun B E=>?_⟩
 have C:=bu w B;have hr0:r<d+2:=by omega
 have xD:r+1<d+3:=by omega
 have hr2:r+2<d+4:=by omega
 have m:u.1.1.1=(aq X).δ ⟨r+1,xD⟩ y.1.1.1:=et ⟨r,hr0⟩ y;have i:u.1.1.2=(aq X).δ ⟨r+1,xD⟩ y.1.1.2:=dh ⟨r,hr0⟩ y;have q:w.1.1.1=(aq X).δ ⟨r+2,hr2⟩ (cC y c).1.1.1:=et ⟨r+1,xD⟩ _;have t:w.1.1.2=(aq X).δ ⟨r+2,hr2⟩ (cC y c).1.1.2:=dh ⟨r+1,xD⟩ _
 have n:∀j≤bM y,aB u.1.1.1 j∧aB u.1.1.2 j->False:=fun j hj ⟨i1,i2⟩=>C.2.2.2.2.1 (by
  rw[E,q,t];exact⟨(f y.1.1.1 y.1.2.1 (cG y a.1).symm (k _ y.1.2.1 (cG y a.1)).symm)▸gx ((aq X).δ ⟨r+1,xD⟩ y.1.1.1) y.1.2.1 _ a.2.2.1 (by omega) hj (m▸i1),(f y.1.1.2 y.1.2.2.1 rfl (k _ y.1.2.2.1 rfl).symm)▸gx ((aq X).δ ⟨r+1,xD⟩ y.1.1.2) y.1.2.2.1 _ a.2.2.1 (by omega) hj (i▸i2)⟩)
 have h:u∉(bE X).obj (op ⦋d⦌):=fun D=>n 0 (mz _) (D (by
  rw[i];change y.1.1.2.aa 0 ((j7 (lF ⟨r+1,xD⟩)) 1)=true
  rw[show(lF ⟨r+1,xD⟩:⦋d+1⦌⟶⦋d+2⦌).toOrderHom 1=1 from mT ((bi (by omega) 1).trans (zM (show 1<r+1 by omega)))];exact a.1))
 have o:=bu u h
 have p:bM u=bM y:=mD (by
  by_contra G;have x:=a.2.2.2.2.2 (bM y+1) (lS _)
  have z:∀(s:au X (d+2)),aB s (bM y+1)->aB ((aq X).δ ⟨r+1,by omega⟩ s) (bM y+1):=fun s=>i9 s (lF ⟨r+1,by omega⟩)
   (mT ((bi (by omega) 0).trans (zM (succ_pos r))))
   fun v A=>by rw[bi (by omega)] at A;split_ifs at A<;>omega
  exact o.2.2.2.2.1 ⟨aQ _ (by omega) (m▸z _ x.1),aQ _ (by omega) (i▸z _ x.2)⟩)
  (by by_contra H;exact n (bM y) z9 (o.2.2.2.2.2 _ (by omega)))
 refine⟨h,mw (mw (mQ ?_ ?_))⟩
 · exact(dK (yZ:=y.1.2.1) (x1:=(cG u o.1).symm) m l p).trans ((f y.1.1.1 y.1.2.1 (cG y a.1).symm (k _ y.1.2.1 (cG y a.1)).symm).trans q.symm)
 · exact(dK (yZ:=y.1.2.2.1) (x1:=rfl) i l p).trans ((f y.1.1.2 y.1.2.2.1 rfl (k _ y.1.2.2.1 rfl).symm).trans t.symm)
lemma gc{X:mP}{d:ℕ}(s:au X (d+1))(h0:s.ab 0=true)(b jm:ℕ)(hb:b=aH s)(yL:b+1≤jm)(yK:jm≤d+1)(q:b=aH (bK s h0 b jm hb yL yK)):bK (bK s h0 b jm hb yL yK) h0 b jm q yL (le_succ_of_le yK)=(aq X).σ ⟨jm+1,by omega⟩ (bK s h0 b jm hb yL yK):=by
 let f:Fin (d+4) →o Fin (d+3):=(j7 (lG ⟨jm,by omega⟩));let e:Fin (d+3) →o Fin (d+2):=(j7 (lG ⟨jm,by omega⟩));let p:Fin (d+4) →o Fin (d+3):=(j7 (lG ⟨jm+1,by omega⟩))
 have c:∀v:Fin (d+4),e (f v)=e (p v):=fun v=>mT (by
  have y:=aY (n:=d+1) (k:=jm) yK (f v);have z:=aY (n:=d+2) (k:=jm) (by omega) v
  have A:=aY (n:=d+1) (k:=jm) yK (p v);have B:=aY (n:=d+2) (k:=jm+1) (by omega) v
  change(e (f v)).1=(e (p v)).1;rw[y,A];change(if(f v).1≤jm then _ else _)=if(p v).1≤jm then _ else _;rw[z,B];split_ifs<;>omega)
 have u:∀v:Fin (d+4),v.1≤jm↔(p v).1≤jm:=fun v=>by{change v.1≤jm↔((j7 (lG _)) v).1≤jm;rw[aY (by omega)];split_ifs<;>omega}
 refine bb (y0 fun i=>mR s.ab (c i)) (y0 fun i=>y0 fun j=>zQ s.aa (c i) (c j)) fun m φ ψ w C=>?_
 rw[jE];by_cases r:s.aa 0 (e (p (φ 0)))=true
 · have l:(bK s h0 b jm hb yL yK).aa 0 ((j7 (lG ⟨jm,lN (le_succ_of_le yK)⟩:⦋d+3⦌⟶⦋d+2⦌)) (φ 0))=true:=by change s.aa 0 (e _)=true;rwa[c (φ 0)]
   have x:s.aa 0 (e (ew b jm yL (le_succ_of_le yK) φ ψ (eQ (s:=bK s h0 b jm hb yL yK) h0 q (le_succ_of_le yK) l w) 0))=true:=by
    rw[b9];split_ifs; · exact l
    · rw[show e ⟨b,_⟩=⟨b,by omega⟩ from mT ((aY (n:=d+1) (k:=jm) yK _).trans (zM (Nat.le_of_succ_le yL)))];exact(bt s h0 _).mpr (by dsimp;exact zA hb)
   refine(bP (s:=bK s h0 b jm hb yL yK) (h0:=h0) (hb:=q) (yL:=yL) (yK:=le_succ_of_le yK) l).trans ((bP x).trans ((bc s (ka (fun a=>by
    repeat rw[b9]
    by_cases g:(ψ a).1≤jm
    · have t:(((j9 (lG ⟨jm,lN (le_succ_of_le yK)⟩:⦋d+3⦌⟶⦋d+2⦌)) ψ) a).1≤jm:=by
       change((j7 (lG _)) (ψ a)).1≤jm;rw[aY (by omega),zM g];exact g
      rw[zM t,zM g,show(if(((j9 (lG ⟨jm+1,lN (Nat.succ_le_succ yK)⟩)) ψ) a).1≤jm then _ else _)=_ from zM ((u (ψ a)).mp g)];exact c (φ a)
    · rw[show(if(((j9 (lG ⟨jm+1,lN (Nat.succ_le_succ yK)⟩)) ψ) a).1≤jm then _ else _)=_ from zN ((u (ψ a)).not.mp g)]
      by_cases t:(((j9 (lG ⟨jm,lN (le_succ_of_le yK)⟩:⦋d+3⦌⟶⦋d+2⦌)) ψ) a).1≤jm
      · rw[zM t,zN g];exact mT ((aY (n:=d+1) (k:=jm) yK _).trans (zM (Nat.le_of_succ_le yL)))
      · rw[zN t])) (ka (fun a=>c (ψ a)))).trans (bP (h0:=h0) (hb:=hb) r).symm))
 · have l:¬(bK s h0 b jm hb yL yK).aa 0 ((j7 (lG ⟨jm,lN (le_succ_of_le yK)⟩:⦋d+3⦌⟶⦋d+2⦌)) (φ 0))=true:=fun h=>r (c (φ 0)▸h)
   exact(dj (s:=bK s h0 b jm hb yL yK) (h0:=h0) (hb:=q) (yL:=yL) (yK:=le_succ_of_le yK) l).trans ((dj (h0:=h0) (hb:=hb) (φ:=f.comp φ) (ψ:=f.comp ψ) l).trans ((bc s (ka (fun a=>c (φ a))) (ka (fun a=>c (ψ a)))).trans (dj (h0:=h0) (hb:=hb) r).symm))
lemma jJ{X:mP}{d:ℕ}(z:(a5 X:mP) _⦋d⦌)(yJ:z∉(bE X).obj (op ⦋d⦌))(t:z∈(a5 X:mP).nonDegenerate d)(p:¬gP z):cC z yJ∈(a5 X:mP).nonDegenerate (d+1):=by
 rw[kn,mem_degenerate_iff];rintro⟨m,C,f,_,E,q⟩;obtain⟨k,g,rfl⟩:=gg C f;let u:=(a5 X:mP).map g.op E;have b:(a5 X:mP).σ k u=cC z yJ:=by rw[<-q,op_comp,Functor.map_comp];rfl
 have a:=bu z yJ;have h:∀r:Fin (d+1),(a5 X:mP).δ r.castSucc ((a5 X:mP).σ r u)=u:=fun r=>kL (ky (X:=(a5 X:mP)) (i:=r)) u;have j:∀r:Fin (d+1),(a5 X:mP).δ r.succ ((a5 X:mP).σ r u)=u:=fun r=>kL (kz (X:=(a5 X:mP)) (i:=r)) u;by_cases B:k.1=bM z-1
 · have y:(a5 X:mP).δ ⟨bM z-1,by omega⟩ (cC z yJ)=u:=by
    rw[show(⟨bM z-1,by omega⟩:Fin (d+2))=k.castSucc from mT B.symm,<-b];exact h k
   have A:z=u:=kk (bB z yJ) (by
    rw[show(⟨bM z,by omega⟩:Fin (d+2))=k.succ from mT (by change bM z=k.1+1;omega),<-b];exact j k)
   obtain⟨l,n⟩:=iN z yJ;rw[y,<-A] at l n;exact a.2.2.2.2.1 ⟨l,n⟩
 · rcases d with _|d'
   · have:=k.2;have:=a.2.1;have:=a.2.2.1;have:=a.2.2.2.1;omega
   have o:∀(r:Fin (d'+1)) (v:(a5 X:mP) _⦋d'⦌),z=(a5 X:mP).σ r v->False:=fun r v D=>((kn _ _).mp t) (D▸σ_mem_degenerate _ _ _);by_cases s:k.1=bM z
   · have x:z=u:=kk (bB z yJ) (by
      rw[show(⟨bM z,by omega⟩:Fin (d'+3))=k.castSucc from mT s.symm,<-b];exact h k)
     have c:bM z≤d'+1:=by have:k.1<d'+2:=k.2;omega
     have e:(a5 X:mP).δ ⟨bM z+1,by change _<d'+3;omega⟩ (cC z yJ)=z:=by{rw[show(⟨bM z+1,by have:=c;omega⟩:Fin (d'+3))=k.succ from mT (by change bM z+1=k.1+1;have:k.1=bM z:=s;omega),<-b,j k,x]}
     have⟨hncy,yC⟩:=(g8 (d:=d') z yJ (bM z) z9 c).2.2 (e.symm▸yJ) (mR bM e);exact p ⟨yJ,c,hncy,yC.trans e⟩
   · have w:(lF ⟨bM z,by omega⟩:⦋d'+1⦌⟶⦋d'+2⦌)≫lG k=lG ⟨if k.1<bM z then k.1 else k.1-1,by have:=k.2;split_ifs<;>omega⟩≫lF ⟨if k.1<bM z then bM z-1 else bM z,by split_ifs<;>omega⟩:=kb (fun v=>mT (by
      have:k.1<d'+2:=k.2;have:=a.2.1;have:=a.2.2.1;have:=a.2.2.2.1;have:=v.2;change((j7 (lG k)) ((j7 (lF ⟨bM z,_⟩)) v)).1=((j7 (lF ⟨_,_⟩)) ((j7 (lG ⟨_,_⟩)) v)).1
      rw[aY (by omega),bi (by omega),bi (by split_ifs<;>omega),aY (by split_ifs<;>omega)];split_ifs<;>omega))
     refine o ⟨if k.1<bM z then k.1 else k.1-1,by have:=k.2;split_ifs<;>omega⟩ ((a5 X:mP).δ ⟨if k.1<bM z then bM z-1 else bM z,by split_ifs<;>omega⟩ u) (kk (bB z yJ) ?_)
     rw[<-b];exact kL (kk ((a5 X:mP).map_comp _ _)
      ((mR _ (mR zD w)).trans ((a5 X:mP).map_comp _ _))) u
lemma jI{X:mP}{d:ℕ}(z:(a5 X:mP) _⦋d+1⦌)(bL:z∈(a5 X:mP).nonDegenerate (d+1))(b0:gP z):∃(H:bM z≤d+1),let y:=(a5 X:mP).δ ⟨bM z,lN H⟩ z
  y∉(bE X).obj (op ⦋d⦌)∧y∈(a5 X:mP).nonDegenerate d∧ ¬gP y∧∃r,cC y r=z:=by
 obtain⟨b2,H,r,E⟩:=b0;dsimp at r E;set y:=(a5 X:mP).δ ⟨bM z,lN H⟩ z;have T:=(kn _ _).mp bL;refine⟨H,r,?_,?_,r,E⟩
 · rw[kn,mem_degenerate_iff];rintro⟨m,hm,f,_,v0,a2⟩;rcases d with _|d'; · omega
   obtain⟨k,g,rfl⟩:=gg hm f;let v:=(a5 X:mP).map g.op v0;have S:(a5 X:mP).σ k v=y:=(kL ((a5 X:mP).map_comp _ _).symm v0).trans a2;have e:=bu y r;have P:=k.2;have D:(aq X).σ k.succ v.1.1.1=y.1.1.1:=kk (gZ k v) (mR (fun u=>u.1.1.1) S);have A:(aq X).σ k.succ v.1.1.2=y.1.1.2:=kk (gY k v) (mR (fun u=>u.1.1.2) S);by_cases b1:k.1+1=bM y
   · have yH:∀(s:au X (d'+1)),aB ((aq X).σ k.succ s) (bM y+1)->aB ((aq X).σ k.succ s) (bM y):=fun s hs m W Y ψ p1 p2 q1 q2 c1 c2 ha=>by
      have:k.1<d'+1:=P;let q:Fin (d'+3) →o Fin (d'+3):=⟨fun a=>if a.1=bM y then ⟨bM y+1,by omega⟩ else a,fun a b h=>mc (by have:a.1≤b.1:=h;dsimp;split_ifs <;>(try dsimp)<;>omega)⟩;have Q:∀a,(q a).1=if a.1=bM y then bM y+1 else a.1:=fun a=>by change(if a.1=bM y then (⟨bM y+1,_⟩:Fin (d'+3)) else a).1=_;split_ifs<;>rfl
      have R:∀a,(j7 (lG k.succ)) (q a)=(j7 (lG k.succ)) a:=fun a=>mT (by
       change((j7 (lG ⟨k.1+1,_⟩)) (q a)).1=((j7 (lG ⟨k.1+1,_⟩)) a).1;rw[aY (by omega),aY (by omega),Q a];split_ifs<;>omega)
      have ai:∀(J:Fin (m+1) →o Fin (d'+3)) x,J x≤ψ x->J x≤q (ψ x):=fun J x hx=>mc (by have:(J x).1≤(ψ x).1:=hx;rw[Q];split_ifs<;>omega)
      have hc:=hs m W Y (q.comp ψ) p1 p2 (fun a=>⟨ai W a (q1 a).1,by change s.aa _ ((j7 (lG k.succ)) (q (ψ a)))=false;rw[R];exact(q1 a).2⟩)
       (fun a=>⟨ai Y a (q2 a).1,by change s.aa _ ((j7 (lG k.succ)) (q (ψ a)))=false;rw[R];exact(q2 a).2⟩)
       c1 c2 fun a lt=>ha a (by have:(q (ψ a)).1<bM y+1:=lt;rw[Q] at this;split_ifs at this<;>omega)
      have he:(j9 (lG k.succ)) (q.comp ψ)=(j9 (lG k.succ)) ψ:=ka (fun a=>R (ψ a));exact(bc s rfl he.symm).trans (hc.trans (bc s rfl he))
     obtain⟨i1,i2⟩:=e.2.2.2.2.2 _ (lS _);exact e.2.2.2.2.1 ⟨D▸yH _ (D.symm▸i1),A▸yH _ (A.symm▸i2)⟩
   · have G:v∉(bE X).obj (op ⦋d'⦌):=fun c=>r (S▸(bE X).map (lG k).op c)
     have i:=bu v G;have:=i.2.2.1;have:=i.2.2.2.1;have:=e.2.2.1;have:=e.2.2.2.1;have ar:aH y.1.1.2=if k.1+1≤aH v.1.1.2 then aH v.1.1.2+1 else aH v.1.1.2:=by{rw[<-A];exact jC v.1.1.2 v.1.2.2.1 k.succ}
     have B:∀j,j≠k.1+2->((aB y.1.1.1 j∧aB y.1.1.2 j)↔(aB v.1.1.1 (if k.1+1<j then j-1 else j)∧aB v.1.1.2 (if k.1+1<j then j-1 else j))):=fun j hj=>by{rw[<-D,<-A];exact and_congr (iT v.1.1.1 k.succ (ms _) j hj) (iT v.1.1.2 k.succ (ms _) j hj)}
     have K:bM y=if k.1+1<bM y then bM v+1 else bM v:=by
      split_ifs with bs
      · apply mD
        · by_contra c
          have:k.1+1≤bM v:=by by_contra g;have w:=(B (bM v+1) (by omega)).mpr (by rw[zN (by omega)];exact i.2.2.2.2.2 _ (lS _));exact e.2.2.2.2.1 ⟨aQ _ (by omega) w.1,aQ _ (by omega) w.2⟩
          have:k.1<d'+1:=P;have p:=(B (bM v+2) (by omega)).mpr (by rw[zM (by omega)];exact i.2.2.2.2.2 (bM v+1) (lS _));exact e.2.2.2.2.1 ⟨aQ _ (by omega) p.1,aQ _ (by omega) p.2⟩
        · by_contra c
          have p:=(B (bM y+1) (by omega)).mp (e.2.2.2.2.2 _ (lS _));rw[zM (by omega)] at p;exact i.2.2.2.2.1 ⟨aQ _ (by omega) p.1,aQ _ (by omega) p.2⟩
      · apply mD
        · by_contra c;exact e.2.2.2.2.1 ((B (bM y) (by omega)).mpr (by rw[zN bs];exact i.2.2.2.2.2 _ (by omega)))
        · by_contra c
          have p:=(B (min (bM v) (k.1+1)) (by omega)).mp (e.2.2.2.2.2 _ (by omega));rw[zN (by omega)] at p;exact i.2.2.2.2.1 ⟨aQ _ (by omega) p.1,aQ _ (by omega) p.2⟩
     have:k.1<d'+1:=P;let l:Fin (d'+2):=⟨if k.1+1<bM y then k.1 else k.1+1,by split_ifs<;>omega⟩;have L:∀u:Fin (d'+3),((j7 (lG k.succ)) u).1=if u.1≤k.1+1 then u.1 else u.1-1:=aY (n:=d'+1) (k:=k.1+1) (by omega)
     have U:∀u:Fin (d'+4),((j7 (lG l.succ)) u).1=if u.1≤l.1+1 then u.1 else u.1-1:=aY (n:=d'+2) (k:=l.1+1) (by have:l.1=if k.1+1<bM y then k.1 else k.1+1:=rfl;split_ifs at this<;>omega)
     have Z:∀(s:au X (d'+1)) w N O,bK ((aq X).σ k.succ s) w (aH y.1.1.2) (bM y) O e.2.2.1 e.2.2.2.1=(aq X).σ l.succ (bK s w (aH v.1.1.2) (bM v) N i.2.2.1 i.2.2.2.1):=fun s w N O=>i5 s w (lG k.succ) (lG l.succ) (mT ((L 0).trans (zM (mz _)))) O e.2.2.1 e.2.2.2.1 N i.2.2.1 i.2.2.2.1 (fun a=>mT (by rw[L,aY (by omega),aY (by omega),U];dsimp[l];have:=a.2;split_ifs at K ⊢<;>omega))
      (fun a=>by rw[U];dsimp[l];have:=a.2;split_ifs at K ⊢<;>omega)
      (mT (by rw[L];have:=i.2.1;dsimp;split_ifs at ar K ⊢<;>omega))
     have M:z=(a5 X:mP).σ l (cC v G):=by
      rw[<-E];refine mw (mw (mQ ?_ ?_))
      · exact(dK (yZ:=y.1.2.1) (x1:=(cG y e.1).symm) D.symm rfl rfl).trans ((Z v.1.1.1 v.1.2.1 (cG v i.1).symm
        (by rw[D,cG y e.1])).trans (gZ l (cC v G)).symm)
      · exact(dK (yZ:=y.1.2.2.1) (x1:=rfl) A.symm rfl rfl).trans ((Z v.1.1.2 v.1.2.2.1 rfl (by rw[A])).trans (gY l (cC v G)).symm)
     exact T (M▸σ_mem_degenerate _ _ _)
 · rcases d with _|d'; · exact id
   rintro⟨_,a0,F,V⟩;dsimp at F V;set u:=(a5 X:mP).δ ⟨bM y,lN a0⟩ y;have t:=db u F;have C:=bu u F
   have M:z=(a5 X:mP).σ ⟨bM u,lN (by have:=t.2.2;omega)⟩ y:=kk E (by
    refine(show ∀(I:(a5 X:mP) _⦋d'+1⦌) (ak:I∉_) (bd:bM u<d'+2),cC u F=I->cC I ak=(a5 X:mP).σ ⟨bM u,bd⟩ I by
     rintro _ ak bd rfl;have a1:=bu _ t.1;refine mw (mw (mQ ?_ ?_))
     · exact(dK (s₂:=(cC u F).1.1.1) (yZ:=u.1.2.1) (x1:=(cG (cC u F) a1.1).symm) rfl t.2.1 t.2.2).trans ((gc u.1.1.1 u.1.2.1 _ _ (cG u C.1).symm C.2.2.1 C.2.2.2.1 (t.2.1.symm.trans (cG (cC u F) a1.1).symm)).trans (gZ ⟨bM u,bd⟩ (cC u F)).symm)
     · exact(dK (s₂:=(cC u F).1.1.2) (yZ:=u.1.2.2.1) (x1:=rfl) rfl t.2.1 t.2.2).trans ((gc u.1.1.2 u.1.2.2.1 _ _ rfl C.2.2.1 C.2.2.2.1 t.2.1.symm).trans (gY ⟨bM u,bd⟩ (cC u F)).symm))
     y r _ V)
   exact T (M▸σ_mem_degenerate _ _ _)
lemma iC{X:mP}{d:ℕ}(y:(a5 X:mP) _⦋d⦌)(f:y∉(bE X).obj (op ⦋d⦌))(k:Fin (d+2))(P:k.1≠bM y)(w:(a5 X:mP) _⦋d⦌)(l:w∉(bE X).obj (op ⦋d⦌))(z:¬gP w)(e:(a5 X:mP).δ k (cC y f)=w):aH w.1.1.2<aH y.1.1.2∨(aH w.1.1.2=aH y.1.1.2∧bM w<bM y):=by
 have b:=bu y f;have u:=bu w l;have C:=db y f;have:=b.2.1;have:=b.2.2.1;have:=b.2.2.2.1;have:=k.2;have r:aH w.1.1.2=if k.1<aH y.1.1.2 then aH y.1.1.2-1 else aH y.1.1.2:=by{rw[<-e,dh,iD _ y.1.2.2.1 k.succ (ms _),C.2.1];change(if k.1+1≤_ then _ else _)=_;split_ifs<;>omega}
 by_cases x:k.1<aH y.1.1.2
 · exact mX (by rw[r,zM x];omega)
 · refine mY ⟨by rw[r,zN x],?_⟩
   have one:∀c,(∀a:Fin (d+2),c≤a.1->bM y<(k.succ.succAbove a).1)->aB w.1.1.1 c∧aB w.1.1.2 c:=fun c I=>by
    have fn:∀(s:au X (d+1)) h0 j,aB ((aq X).δ k.succ (bK s h0 _ _ j b.2.2.1 b.2.2.2.1)) c:=fun s h0 j m A B q J K L M G H p=>by
     refine(bP (s:=s) (h0:=h0) (hb:=j) (φ:=(j9 (lF k.succ)) A) (ψ:=(j9 (lF k.succ)) q) (h₁:=J) (h₂:=fun a=>⟨(kS k.succ).monotone (L a).1,(L a).2⟩) G).trans ((bc s ?_ rfl).trans (bP (s:=s) (h0:=h0) (hb:=j) (φ:=(j9 (lF k.succ)) B) (ψ:=(j9 (lF k.succ)) q) (h₁:=K) (h₂:=fun a=>⟨(kS k.succ).monotone (M a).1,(M a).2⟩) H).symm)
     exact ka (fun i=>by
      dsimp only;rw[b9,b9];split_ifs with g
      · exact mR (j7 (lG _)) (mR k.succ.succAbove (p i (Nat.lt_of_not_ge fun h=>not_le_of_gt (I (q i) h) g)))
      · rfl)
    rw[<-e,et,dh];exact⟨fn _ y.1.2.1 (cG y b.1).symm,fn _ y.1.2.2.1 rfl⟩
   have v:∀a:Fin (d+2),(k.succ.succAbove a).1=if a.1<k.1+1 then a.1 else a.1+1:=bi (n:=d+1) (k:=k.1+1) (by omega)
   by_cases O:k.1<bM y
   · by_contra F
     have⟨i1,i2⟩:=one (bM y) fun a p=>by rw[v];split_ifs<;>omega
     exact u.2.2.2.2.1 ⟨aQ _ (by omega) i1,aQ _ (by omega) i2⟩
   · have⟨i1,i2⟩:=one (bM y+1) fun a p=>by
      rw[v];split_ifs<;>omega
     have N:bM w≤bM y:=by{by_contra c;exact u.2.2.2.2.1 ⟨aQ _ (by omega) i1,aQ _ (by omega) i2⟩}
     by_contra F;have D:bM w=bM y:=by omega
     rcases d with _|d'; · omega
     have o:k=⟨(k.1-1)+1,by change _<d'+3;omega⟩:=mT (by change k.1=k.1-1+1;omega)
     have⟨yA,yC⟩:=(g8 (d:=d') y f (k.1-1) (by omega) (by omega)).2.2
      (o▸e.symm▸l) ((mR bM (o▸e)).trans D)
     have t:(a5 X:mP).δ ⟨bM w,by omega⟩ w=(a5 X:mP).δ ⟨k.1-1,by omega⟩ y:=by
      conv_lhs=>arg 2;rw[<-e]
      have E:(lF ⟨bM w,by omega⟩:⦋d'⦌⟶⦋d'+1⦌)≫lF k=lF ⟨k.1-1,by omega⟩≫lF ⟨bM y,by omega⟩:=kb (fun a=>mT (by
        change((j7 (lF k)) ((j7 (lF ⟨bM w,_⟩)) a)).1=((j7 (lF ⟨bM y,_⟩)) ((j7 (lF ⟨k.1-1,_⟩)) a)).1;rw[bi (by omega),bi (by omega),bi (by omega),bi (by omega)];have:=a.2;split_ifs<;>omega))
      exact(kL (kk ((a5 X:mP).map_comp _ _) ((mR _ (mR zD E)).trans ((a5 X:mP).map_comp _ _))) _).trans (mR ((a5 X:mP).δ ⟨k.1-1,by omega⟩) (bB y f))
     refine z ⟨l,by omega,t.symm▸yA,?_⟩
     exact(show ∀u' (_:u'=_) h',cC u' h'=cC _ yA by rintro _ rfl _;rfl) _ t _|>.trans (yC.trans (o▸e))
lemma iO(X:mP):anodyneExtensions.{0} (bE X).ι:=by
 let S2:Type:={p:Σ d:ℕ,(a5 X:mP) _⦋d⦌ //
  p.2∉(bE X).obj (op ⦋p.1⦌)∧p.2∈(a5 X:mP).nonDegenerate p.1∧¬gP p.2}
 have l:∀{Y:mP}{d:ℕ}{a b:Y _⦋d⦌},S.mk a=S.mk b->a=b:=by{intro _ _ _ _ h;cases h;rfl}
 let pc:(bE X).PairingCore:=
  {ι:=S2
   dim:=fun p=>p.1.1
   simplex:=fun p=>cC p.1.2 p.2.1
   index:=fun p=>⟨bM p.1.2,lN (bu p.1.2 p.2.1).2.2.2.1⟩
   nonDegenerate₁:=fun p=>jJ p.1.2 p.2.1 p.2.2.1 p.2.2.2
   nonDegenerate₂:=fun p=>(bB p.1.2 p.2.1).symm▸p.2.2.1
   notMem₁:=fun p=>(db p.1.2 p.2.1).1
   notMem₂:=fun p=>(bB p.1.2 p.2.1).symm▸p.2.1
   type₁_ne_type₂':=fun p q h=>by
    rw[bB q.1.2 q.2.1] at h;have c:p.1.1+1=q.1.1:=mR S.dim h;rcases p with⟨⟨dp,zp⟩,hp1,hp2,hp3⟩;rcases q with⟨⟨dq,zq⟩,hq1,hq2,hq3⟩;dsimp at c;subst c;obtain rfl:cC zp hp1=zq:=l h;have g:=db zp hp1;refine hq3 ⟨hq1,g.2.2▸(bu zp hp1).2.2.2.1,?_⟩
    have m:(a5 X:mP).δ ⟨bM (cC zp hp1),lN (g.2.2▸(bu zp hp1).2.2.2.1)⟩ (cC zp hp1)=zp:=(mR (fun i=>(a5 X:mP).δ i (cC zp hp1)) (mT g.2.2)).trans (bB zp hp1);refine⟨m.symm▸hp1,?_⟩
    have:∀(u:(a5 X:mP) _⦋dp⦌) (_:u=zp) hnc',cC u hnc'=cC zp hp1:=by{rintro _ rfl _;rfl}
    exact this _ m _
   surjective':=fun w=>by
    obtain⟨d,z,r,o,rfl⟩:=w.mk_surjective;by_cases j:gP z
    · cases d with
      | zero=>exact mG j
      | succ s=>
       obtain⟨M,E,G,F,_,A⟩:=jI z r j;refine⟨⟨⟨s,_⟩,E,G,F⟩,mX ?_⟩
       exact mR (fun t:(a5 X:mP) _⦋s+1⦌=>S.mk t) A.symm
    · refine⟨⟨⟨d,z⟩,o,r,j⟩,mY ?_⟩
      exact mR (fun t:(a5 X:mP) _⦋d⦌=>S.mk t) (bB z o).symm
   injective_type₁':=fun{p q} h=>by
    have c:p.1.1=q.1.1:=Nat.succ.inj (mR S.dim h);rcases p with⟨⟨dp,zp⟩,hp1,hp2,hp3⟩;rcases q with⟨⟨dq,zq⟩,hq1,hq2,hq3⟩;dsimp at c;subst c;have e:cC zp hp1=cC zq hq1:=l h;have H:bM zp=bM zq:=(db zp hp1).2.2.symm.trans ((mR bM e).trans (db zq hq1).2.2);have J:zp=zq:=kk (bB zp hp1) (((mR (fun i=>(a5 X:mP).δ i (cC zp hp1)) (mT H)).trans (mR ((a5 X:mP).δ _) e)).trans (bB zq hq1));subst J;rfl
   injective_type₂':=fun{p q} h=>by
    rw[bB p.1.2 p.2.1,bB q.1.2 q.2.1] at h;have c:p.1.1=q.1.1:=mR S.dim h;rcases p with⟨⟨dp,zp⟩,hp1,hp2,hp3⟩;rcases q with⟨⟨dq,zq⟩,hq1,hq2,hq3⟩;dsimp at c;subst c;obtain rfl:zp=zq:=l h;rfl}
 have:pc.IsProper:=
  {isUniquelyCodimOneFace:=fun p=>(iff _ _).mpr
    ⟨pc.index p,rfl,fun k v=>mT (by
     rw[bB p.1.2 p.2.1] at v;by_contra I
     rcases iC p.1.2 p.2.1 k I p.1.2 p.2.1 p.2.2.2 v with h|⟨_,h⟩<;>omega)⟩}
 let L:pc.WeakRankFunction ℕ:=
  {rank:=fun p=>aH p.1.2.1.1.2*(p.1.1+3)+bM p.1.2
   lt:=fun{x y} hxy' xP=>by
    rcases hxy' with⟨hxy,xJ⟩;obtain⟨f,K,C⟩:=N.le_iff_exists_mono.mp xJ.le;have c:x.1.1=y.1.1:=xP;rcases x with⟨⟨dx,zx⟩,hx1,hx2,hx3⟩;rcases y with⟨⟨dy,zy⟩,hy1,hy2,hy3⟩;change dx=dy at c;subst c;obtain⟨k,rfl⟩:=@eq_δ_of_mono dx f K;have n:(a5 X:mP).δ k (cC zy hy1)=zx:=(show(a5 X:mP).δ k (cC zy hy1)=(a5 X:mP).δ ⟨bM zx,_⟩ (cC zx hx1) from C).trans (bB zx hx1)
    have B:k.1≠bM zy:=fun e=>hxy (by
     have:zx=zy:=kk n ((mR (fun i=>(a5 X:mP).δ i (cC zy hy1)) (mT e)).trans (bB zy hy1));subst this;rfl)
    have O:bM zx<dx+3:=Nat.lt_succ_of_lt (lN (bu zx hx1).2.2.2.1);rcases iC zy hy1 k B zx hx1 hx3 n with h|⟨e,h⟩
    · change aH zx.1.1.2*(dx+3)+bM zx<aH zy.1.1.2*(dx+3)+bM zy
      have D:(aH zx.1.1.2+1)*(dx+3)≤aH zy.1.1.2*(dx+3):=Nat.mul_le_mul_right _ h;rw[Nat.add_mul,Nat.one_mul] at D;omega
    · change aH zx.1.1.2*(dx+3)+bM zx<aH zy.1.1.2*(dx+3)+bM zy
      rw[e];omega}
 have:pc.IsRegular:=L.isRegular;exact pc.pairing.anodyneExtensions
lemma gm(X:mP):lb (a5 X:mP):=(aR (dA (iO X))).mp
  (fz X)
lemma iP(X:mP):(gX X).inv≫lv (inf_le_left:fa X ⊓ a5 X≤fa X)=(bS X▷X)≫(dD X).inv:=kc (fun⟨n⟩=>fun⟨⟨u,wE⟩,wN⟩=>by
  induction n using lr with|_ d=>
  exact mw (mw (mQ (mR (fun w=>a7 w wN) (show u=(aq X).δ 0 (a7 u wE) from bb rfl rfl fun _ _ _ _ _=>rfl))
   rfl)))
lemma fZ(X:mP):Mono (bS X▷X):=by
 rw[kM];intro⟨n⟩;induction n using lr with|_ d=>
 rw[lx];rintro⟨⟨a,b⟩,wN⟩ ⟨⟨wV,v5⟩,wE⟩ h;have m:wN=wE:=mR Prod.snd h;have i:a7 a b=a7 wV v5:=mR (fun p=>p.1.1) h;have g:∀(u:(aq X) _⦋d⦌) (y:X _⦋d⦌),(aq X).δ 0 (a7 u y)=u:=fun _ _=>bb rfl rfl fun _ _ _ _ _=>rfl;have l:a=wV:=kk (g a b) ((mR ((aq X).δ 0) i).trans (g wV v5));have e:∀(u:(aq X) _⦋d⦌) (y:X _⦋d⦌),(a7 u y).ag d (aG 0) ⟨Fin.succ,fun _ _ c=>kT c⟩ (fun _ _=>rfl) (fun _=>⟨mx _,rfl⟩)=y:=fun _ y=>(mR (fun f:⦋d⦌⟶⦋d⦌=>X.map f.op y) (kb (fun _=>rfl))).trans (kL (X.map_id _) y)
 have k:∀(w:au X (d+1)) (j:w=a7 wV v5),w.ag d (aG 0) ⟨Fin.succ,fun _ _ c=>kT c⟩ (by rintro _ _;subst j;rfl) (by intro _;subst j;exact⟨mx _,rfl⟩)=v5:=by{rintro _ rfl;exact e wV v5}
 have o:b=v5:=kk (e a b) (k _ i);subst l o m;rfl
lemma iK(X:mP):mJ (bS X▷X) ((gX X).inv≫lv (inf_le_right:fa X ⊓ a5 X≤a5 X)) ((dD X).inv≫(fa X).ι) (a5 X).ι:=by
 have a:mJ (lv (inf_le_left:fa X ⊓ a5 X≤fa X)) (lv (inf_le_right:fa X ⊓ a5 X≤a5 X)) (fa X).ι (a5 X).ι:=d6 (fa X) (a5 X) (top_unique fun _ z _=>by
  cases g:z.1.1.aa 0 1 with|false=>exact mX g|true=>exact mY fun _=>g)
 exact⟨⟨by
  rw[<-z1,<-iP X,z1,a.w,<-z1]⟩,⟨PushoutCocone.IsColimit.mk _
  (fun s=>a.desc ((dD X).hom≫s.inl) s.inr (by
   have c:(gX X).inv≫lv (inf_le_left:fa X ⊓ a5 X≤fa X)≫(dD X).hom≫s.inl=(bS X▷X)≫s.inl:=by{rw[<-z1,iP X,z1,Iso.inv_hom_id_assoc]}
   have b:=(gX X).hom≫=(c.trans s.condition);simpa only[<-z1,Iso.hom_inv_id,Category.id_comp] using b))
  (fun s=>by rw[z1,a.inl_desc,Iso.inv_hom_id_assoc])
  (fun s=>a.inr_desc _ _ _)
  (fun s m c d=>a.hom_ext
   (by
    have b:=(dD X).hom≫=c;rw[<-z1,<-z1,Iso.hom_inv_id,lU] at b;exact b.trans (a.inl_desc _ _ _).symm)
   (d.trans (a.inr_desc _ _ _).symm))⟩⟩
def go{X:mP}{d:ℕ}(c:bF X d):au X (d+1) where
 ab:=Fin.cases (motive:=fun _=>Bool) true c.al
 aa i j:=Fin.cases (motive:=fun _=>Bool) true c.al i&&Fin.cases (motive:=fun _=>Bool) true c.al j
 ac _:=Bool.and_self _
 ad _ _:=Bool.and_comm _ _
 ae _ _ _ a b:=(and_eq_true _ _).mpr ⟨((and_eq_true _ _).mp a).1,((and_eq_true _ _).mp b).2⟩
 af _ j k _ K h:=(and_eq_true _ _).mpr ⟨((and_eq_true _ _).mp h).1,by
  cases j using Fin.cases with|zero=>rfl|succ T=>
  cases k using Fin.cases with|zero=>exact mW K (by simp)|succ U=>
  exact c.an T U (kW K) ((and_eq_true _ _).mp h).2⟩
 ag m _ v l t:=c.ah m ⟨fun a=>(v a).pred (fun e=>by have:=(t a).2;rw[((and_eq_true _ _).mp (l a a)).1,e] at this;cases this),fun _ _ h=>mc (lg (v.monotone h) 1)⟩ (fun a=>by have:=(t a).2;rw[((and_eq_true _ _).mp (l a a)).1,Bool.true_and,<-mn (v a) (fun e=>by have:=(t a).2;rw[((and_eq_true _ _).mp (l a a)).1,e] at this;cases this)] at this;exact this)
 aj M N V _ v l t:=c.am M N V ⟨fun a=>(v a).pred (fun e=>by have:=(t a).2;rw[((and_eq_true _ _).mp (l a a)).1,e] at this;cases this),fun _ _ h=>mc (lg (v.monotone h) 1)⟩ (fun a=>by have:=(t a).2;rw[((and_eq_true _ _).mp (l a a)).1,Bool.true_and,<-mn (v a) (fun e=>by have:=(t a).2;rw[((and_eq_true _ _).mp (l a a)).1,e] at this;cases this)] at this;exact this)
def f3(X:mP):bU X⟶mH (aq X) (aF X) where
 app _:=ml fun c=>⟨go c,bb rfl rfl fun _ _ _ _ t=>by cases (t 0).2⟩
 naturality:=fun⟨wB⟩ ⟨wC⟩ θ=>kQ _ _ fun c=>by
  induction wB using lr with|_ W=>induction wC using lr with|_ Y=>
  exact mw (bb (y0 (Fin.cases rfl fun _=>rfl)) (y0 (Fin.cases (y0 (Fin.cases rfl fun _=>rfl)) fun _=>y0 (Fin.cases rfl fun _=>rfl))) fun m u v l t=>by
   have hv:∀a,v a≠0:=fun a g=>by have ha:=((and_eq_true _ _).mp (l a a)).1;have hb:=(t a).2;change(Fin.cases (motive:=fun _=>Bool) true _ (u a)&&Fin.cases (motive:=fun _=>Bool) true _ (v a))=false at hb;rw[ha,g] at hb;cases hb
   exact(show ∀(p q:Fin (m+1) →o Fin (W+1)),p=q->∀h1 h2,c.ah m p h1=c.ah m q h2 by rintro _ _ rfl _ _;rfl) ((j9 θ.unop) ⟨fun a=>(v a).pred (hv a),fun _ _ h=>mc (lg (v.monotone h) 1)⟩) ⟨fun a=>((j7 (mt θ.unop)) (v a)).pred (by cases g:v a using Fin.cases with|zero=>exact mG (hv a g)|succ _=>exact Fin.succ_ne_zero _),fun _ _ h=>mc (lg ((j8 (mt θ.unop)) (v.monotone h)) 1)⟩ (ka fun a=>by cases g:v a using Fin.cases with|zero=>exact mG (hv a g)|succ i=>exact(mR (j7 θ.unop) (mT (show(v a).1-1=i.1 by rw[g];rfl))).trans (mT (show((j7 (mt θ.unop)) (v a)).1-1=((j7 θ.unop) i).1 by rw[g];rfl)).symm) _ _)
lemma g3(X:mP)(R:lb (y4 (aI X▷X) (lp (X⊗X)))):lb (y3 (kA (𝟙 (aq X)) (𝟙 (aq X))) (mg (aq X⊗aq X) (aF X,aF X))):=by
 let C:=aq X;let o:X⟶C⊗X:=kA (mF (ba X)) (𝟙 X);let f:=f3 X
 have L:f≫jj X=𝟙 _:=kc (fun⟨n⟩=>fun c=>by
  induction n using lr with|_ d=>exact aN rfl fun _ _ _ _=>rfl)
 have F:(o▷X)≫(bS X▷X)=(aI X▷X)≫(f▷X):=by
  rw[<-comp_whiskerRight,<-comp_whiskerRight];congr 1;refine kc (fun⟨n⟩=>fun x=>?_)
  induction n using lr with|_ d=>
  exact mw (bb (y0 (Fin.cases rfl fun _=>rfl)) (y0 (Fin.cases (y0 (Fin.cases rfl fun _=>rfl)) fun _=>y0 (Fin.cases rfl fun _=>rfl))) fun _ q _ l _=>zO (by cases g:q 0 using Fin.cases with|zero=>rfl|succ _=>have:=l 0 0;rw[g] at this;cases this))
 have E:∀{A B:mP}(u:A⟶B),Mono u->Mono (u▷X):=fun{A B} u G=>(kM _).mpr fun n=>(lx _).mpr fun a b h=>mQ (((lx _).mp ((kM u).mp G n)) (mR (Prod.fst:B.obj n×X.obj n->_) h)) (mR (Prod.snd:B.obj n×X.obj n->_) h);have:Mono (o▷X):=E o (mono_of_mono_fac (lift_snd _ _));have:Mono (f▷X):=E f (mono_of_mono_fac L);have:Mono (aI X▷X):=E _ (gv X);have:Mono (bS X▷X):=fZ X;have S:Mono (desc (f▷X) (bS X▷X) F.symm):=gw _ fun⟨n⟩ ⟨c,y⟩ ⟨⟨r,x⟩,y'⟩ e=>by
  induction n using lr with|_ d=>
  obtain rfl:y=y':=mR Prod.snd e;have D:(f.app (op ⦋d⦌) c).1=((bS X).app (op ⦋d⦌) (r,x)).1:=mR (fun p=>p.1.1) e;have z:∀i,c.al i=false:=fun i=>mR (fun s:au X (d+1)=>s.aa 0 i.succ) D;refine⟨(x,y),mQ (aN (y0 fun i=>(z i).symm) fun m q _ hq=>by
   have hD:=mR (fun s:au X (d+1)=>if h:s.aa 0 0=true∧∀a,s.aa 0 (q a).succ=false then s.ag m ⟨fun _=>0,fun _ _ _=>z9⟩ ⟨fun a=>(q a).succ,fun _ _ h=>kT (q.monotone h)⟩ (fun _ _=>h.1) (fun a=>⟨mx _,h.2 a⟩) else c.ah m q hq) D
   dsimp only at hD;rw[zO ⟨rfl,fun a=>z (q a)⟩,zO ⟨rfl,fun _=>rfl⟩] at hD;exact hD.symm) rfl,mQ (mQ (bb (t:=(mF (ba X)).app (op ⦋d⦌) x)
    (y0 fun i=>kk (mR (fun s:au X (d+1)=>s.ab i.succ) D) (show c.al i=false from z i))
    (y0 fun i=>y0 fun j=>kk (mR (fun s:au X (d+1)=>s.aa i.succ j.succ) D) (show(c.al i&&c.al j)=false by rw[z i];rfl))
    fun _ q _ l _=>by cases kk (av r (l 0 0)) (kk (mR (fun s:au X (d+1)=>s.ab (q 0).succ) D) (show c.al (q 0)=false from z _))).symm rfl) rfl⟩
 have J:∀{A B:mP}(u:A⟶B),lo u->lo (u▷X):=fun u G=>tensorHom_id u X▸b7 G (bm X);have:IsIso (kD (Δ[0]:mP) X):=⟨kA (lp X) (𝟙 X),kt _ _ (kX _ _) (by simp),by simp⟩;have O:lo (o▷X):=J o (bh (show lo ((lp C⊗ₘ 𝟙 X)≫kD Δ[0] X) from aZ (b7 (bZ X) (bm X)) (aO _)) (by simpa[o] using bm X))
 have P:lo (f▷X):=J f (bh (cb X) ((kX (f≫lp (mH C (aF X))) (lp _))▸cK X));have H:=iK X;have Q:lb (fM X):=(aR (cM (kV (aI X▷X) ((o▷X)≫_)) H (o▷X) (f▷X) (𝟙 _) (desc ((f▷X)≫(dD X).inv≫(fa X).ι) (a5 X).ι (by rw[<-z1,<-F,z1,H.w];simp only[z1]))
  F (lV _).symm (inl_desc _ _ _).symm (inr_desc _ _ _).symm S O P (bm _))).mp
  (eH _ _ (gm X) R)
 exact(aR (aO (fV (aF X,aF X)).hom)).mpr ((aR (aO (jN X).hom)).mpr Q)
lemma eO(X:mP)(t:lb (aK X)):IsSifted (aq X):=by
 let C:=aq X;let f:=ba X;let o:=aF X;let g:X⊗X⟶bU X⊗X:=aI X▷X;let b:=lp X;let yX:=lp (X⊗X);have k:∀w:C _⦋0⦌,lb (y3 (mg C f) (mg C w)):=fun w=>by{have:=gq X;exact(aR (aO (mq (mg C f) (mg C w)))).mpr ((en w).elim (fun e=>e▸(aR (aO (mg C f))).mpr (bZ X)) fun e=>e▸cb X)}
 refine⟨⟨f⟩,fun⟨r,j⟩=>?_⟩
 rcases en r with rfl|rfl
 · exact(aR (aO (fV (f,j)).hom)).mpr (k j)
 rcases en j with rfl|rfl
 · exact(aR (aO ((fV (o,f)).trans (pullbackSymmetry _ _)).hom)).mpr (k o)
 refine g3 X ?_
 let a:Δ[0]⊗X≅X:={hom:=kD Δ[0] X,inv:=kA b (𝟙 X),hom_inv_id:=kt _ _ (kX _ _) (by simp),inv_hom_id:=by simp};let i:=pushout.inl (aI X) b;let d:=pushout.inr (aI X) b;let y7:X⟶aK X⊗X:=a.inv≫(d▷X);have c:=(kV (aI X) b).map (z7 X);have n:(b▷X)=kD X X≫a.inv:=kt _ _ (kX _ _) rfl;have l:y7≫kD _ X=𝟙 X:=(z1 (lift b (𝟙 X)) (d▷X) (snd _ X)).trans (by rw[whiskerRight_snd,lift_snd]);have:Mono y7:=mono_of_mono_fac l;have:IsIso a.hom:=a.isIso_hom;have p:lo y7:=bh (show lo ((lp _⊗ₘ 𝟙 X)≫a.hom) from aZ (b7 t (bm X)) (aO _)) (l.symm▸bm X)
 let h:aK X⊗X⟶y4 g yX:=c.desc (pushout.inl g yX) (a.hom≫b≫pushout.inr g yX) (by
  change g≫_=(b▷X)≫_;rw[n,z1,a.inv_hom_id_assoc,z4,<-z1,kX (_≫b) yX])
 have:IsIso a.inv:=a.isIso_inv
 have q:mJ y7 b h (pushout.inr g yX):=⟨⟨by
  exact(z1 a.inv (d▷X) h).trans ((mR (a.inv≫·) (c.inr_desc _ _ _)).trans (a.inv_hom_id_assoc _))⟩,⟨PushoutCocone.IsColimit.mk _
  (fun s=>desc ((i▷X)≫s.inl) s.inr (by
   exact(ma (aI X▷X) (i▷X) s.inl).symm.trans ((mR (·≫s.inl) (c.w.trans ((mR (·≫(d▷X)) n).trans (ma (kD X X) a.inv (d▷X))))).trans ((ma (kD X X) y7 s.inl).trans ((mR (kD X X≫·) s.condition).trans ((ma _ _ _).symm.trans (mR (·≫s.inr) (kX _ yX))))))))
  (fun s=>c.hom_ext ((c.inl_desc_assoc _ _ _ _).trans (inl_desc _ _ _))
   ((cancel_epi a.inv).mp ((ma a.inv _ _).symm.trans (((mR (·≫_) (ma a.inv _ h)).trans (ma a.inv _ _)).trans ((mR (a.inv≫·) (c.inr_desc_assoc _ _ _ _)).trans ((a.inv_hom_id_assoc _).trans ((ma b _ _).trans ((mR (b≫·) (inr_desc _ _ _)).trans s.condition.symm))))))))
  (fun _=>inr_desc _ _ _)
  (fun s m u v=>z2
   (((c.inl_desc_assoc _ _ _ _).symm.trans ((i▷X)≫=u)).trans (inl_desc _ _ _).symm) (v.trans (inr_desc _ _ _).symm))⟩⟩
 exact(aR (bk q p)).mp c5
lemma bO{Z:mP}{n:ℕ}(k:Fin (n+2))(u:Δ[n+1]⟶Z):lR (stdSimplex.δ k≫u)=Z.δ k (lR u):=(k5 _ _).trans ((mR (u.app (op ⦋n⦌))
  (show lR (stdSimplex.δ k)=Δ[n+1].δ k (mj (𝟙 ⦋n+1⦌)) from lu (lV _).symm)).trans (kL (u.naturality (lF k).op)
   (mj (𝟙 ⦋n+1⦌))))
def cN{G:Type}[Group G]{m:ℕ}(u:(zT (mK G)) _⦋m⦌)(x y:Fin (m+1)):G:=(u.map (z8 (mx y)):G)*(u.map (z8 (mx x)):G)⁻¹
lemma iI{G:Type}[Group G]{m:ℕ}(u:(zT (mK G)) _⦋m⦌){x y:Fin (m+1)}(h:x≤y):cN u x y=(u.map (z8 h):G):=by
 have a:(u.map (z8 (mx y)):G)=(u.map (z8 h):G)*(u.map (z8 (mx x)):G):=u.map_comp (z8 (mx x)) (z8 h);rw[cN,a,mul_inv_cancel_right]
lemma jK{G:Type}[Group G]{a b:ℕ}(u:(zT (mK G)) _⦋a⦌)(φ:⦋b⦌⟶⦋a⦌)(x y:Fin (b+1)):cN ((zT (mK G)).map φ.op u) x y=cN u (φ.toOrderHom x) (φ.toOrderHom y):=by
 have c:(u.map (z8 ((j8 φ) (mx x))):G)=cN u (φ.toOrderHom 0) (φ.toOrderHom x):=(iI u ((j8 φ) (mx x))).symm;have d:(u.map (z8 ((j8 φ) (mx y))):G)=cN u (φ.toOrderHom 0) (φ.toOrderHom y):=(iI u ((j8 φ) (mx y))).symm;change(u.map (z8 ((j8 φ) (mx y))):G)*(u.map (z8 ((j8 φ) (mx x))):G)⁻¹=_;rw[c,d];simp only[cN,mul_inv_rev,inv_inv,y2,inv_mul_cancel_left]
lemma eC{G:Type}[Group G]:(zT (mK G)).KanComplex:=by
 let BG:mP:=zT (mK G)
 suffices ∀(n:ℕ) (i:Fin (n+2)) (B:(Λ[n+1,i]:mP)⟶BG),∃g:Δ[n+1]⟶BG,B=Λ[n+1,i].ι≫g by
  rw[KanComplex.iff];intro n i f W;obtain⟨g,K⟩:=this n i (horn.IsCompatible.desc (f:=f) W);exact⟨g,fun j d=>by rw[<-horn.ι_ι i j d,z1,<-K,horn.IsCompatible.ι_desc]⟩
 intro n i B;let s:∀j:Fin (n+2),j≠i->BG _⦋n⦌:=fun j d=>lR (mV i j d≫B);cases n with
 | zero=>
  let wM:Fin 2:=1-i;have S:wM≠i:=by fin_cases i<;>decide
  refine⟨k6 (BG.σ 0 (s wM S)),(horn.hom_ext _ _ fun j d=>?_).symm⟩
  obtain rfl:j=wM:=by fin_cases i<;>fin_cases j<;>simp_all [wM]
  exact ext₀ rfl
 | succ m=>
  by_cases J:0< i∧i<last (m+2)
  · obtain⟨g,K⟩:=kN J.1 J.2 B;exact⟨g,K⟩
  have L:i=0∨i=last (m+2):=by
   rcases eq_or_lt_of_le (mx i) with h|h; · exact mX h.symm
   exact mY (mD (my i) (zJ fun U=>J ⟨h,U⟩))
  let o:∀j x:Fin (m+3),x≠j->{a:Fin (m+2) // j.succAbove a=x}:=fun j x h=>⟨lZ (Fin.exists_succAbove_eq h),k8 (Fin.exists_succAbove_eq h)⟩
  have O:∀{e k}(C:e≠i)(h₂:k≠i) r w A w4,e.succAbove r=k.succAbove A->e.succAbove w=k.succAbove w4->cN (s e C) r w=cN (s k h₂) A w4:=by
   have M:∀{e k}(C:e≠i)(h₂:k≠i){r w A w4},r≤w->A≤w4->e.succAbove r=k.succAbove A->e.succAbove w=k.succAbove w4->cN (s e C) r w=cN (s k h₂) A w4:=by
    intro e k C h₂ r w A w4 l1 R E F;let D:∀{a b:Fin (m+2)},a≤b->(⦋1⦌⟶⦋m+1⦌):=fun{a b} h=>k3 ⟨fun t=>if t=0 then a else b,fun u v ai=>by fin_cases u<;>fin_cases v<;>simp_all⟩
    have Y:zG (D l1)≫mV i e C=zG (D R)≫mV i k h₂:=by
     apply(cancel_mono Λ[m+2,i].ι).mp;simp only[z1,horn.ι_ι]
     change zG (D l1≫lF e)=zG (D R≫lF k);exact mR zG (kb (fun t=>by fin_cases t<;>simpa[D]))
    have P:=mR (fun g=>cN (lR (g≫B)) 0 1) Y;have Z:∀{a b}(l:a≤b) j (d:j≠i),cN (lR (zG (D l)≫(mV i j d≫B))) 0 1=cN (s j d) a b:=fun l j d=>(mR (fun u=>cN u 0 1) ((k5 _ _).trans (kL ((mV i j d≫B).naturality (D l).op) (mj (𝟙 _))))).trans (jK (s j d) (D l) 0 1);simpa only[z1,Z] using P
   intro e k C h₂ r w A w4 E F;rcases zL r w with l1|l1
   · exact M C h₂ l1 ((kS k).le_iff_le.mp (E▸F▸(kS e).monotone l1)) E F
   · simpa only[cN,mul_inv_rev,inv_inv] using mR Inv.inv
      (M C h₂ l1 ((kS k).le_iff_le.mp (F▸E▸(kS e).monotone l1)) F E)
  let q:Fin (m+3):=if i=0 then 1 else 0;let jB:Fin (m+3):=if i=0 then 2 else 1;have H:q≠i:=by rcases L with rfl|rfl <;>(dsimp[q];intro c;cases c)
  have I:jB≠i:=by rcases L with rfl|rfl <;>(dsimp[jB];intro c;cases c)
  have T:q≠jB:=by dsimp[q,jB];split_ifs <;>(intro c;cases c)
  let p:Fin (m+3)->G:=fun x=>if hx:x=q then cN (s jB I) (o jB i I.symm).1 (o jB x (hx▸T)).1 else cN (s q H) (o q i H.symm).1 (o q x hx).1;let σ:BG _⦋m+2⦌:={obj:=fun _=>mf G,map:=fun{x y} _=>p y*(p x)⁻¹,map_id:=fun x=>mul_inv_cancel (p x),map_comp:=fun{x y z} _ _=>show p z*(p x)⁻¹=(p z*(p y)⁻¹)*(p y*(p x)⁻¹) by rw[y2,inv_mul_cancel_left]};refine⟨(lR (X:=BG)).symm σ,(horn.hom_ext _ _ fun j d=>?_).symm⟩
  have V:(Λ[m+2,i].ι≫(lR (X:=BG)).symm σ).app _ (horn.face i j d)=BG.δ j σ:=(k5 (mV i j d) _).symm.trans (by rw[<-z1,horn.ι_ι,k5];exact(kL (((lR (X:=BG)).symm σ).naturality (lF j).op) (mj (𝟙 _))).trans (mR (BG.δ j) (SSet.yonedaEquiv.apply_symm_apply σ)));rw[V,show B.app _ (horn.face i j d)=s j d from (k5 _ _).symm];refine CategoryTheory.Functor.ext (fun _=>rfl) fun a b N=>?_
  have Q:∀c,p (j.succAbove c)=cN (s j d) (o j i d.symm).1 c:=fun c=>by
   dsimp[p];split_ifs with P
   · exact O I d _ _ _ _ ((o jB i I.symm).2.trans (o j i d.symm).2.symm) (o jB (j.succAbove c) (P▸T)).2
   · exact O H d _ _ _ _ ((o q i H.symm).2.trans (o j i d.symm).2.symm) (o q (j.succAbove c) P).2
  simp only[eqToHom_refl,Category.id_comp,Category.comp_id];change p (j.succAbove b)*(p (j.succAbove a))⁻¹=(s j d).map (z8 (leOfHom N));rw[<-iI (s j d) (leOfHom N),Q a,Q b];simp[cN,y2]
lemma g7{X:mP}{G:Type}[Group G](π:X⟶zT (mK G))(ak:X _⦋0⦌)(eg:∀c:Δ[0]⟶zT (mK G),¬lq π (lp X≫c)):¬AdmitsFinalIdempotent (aq X):=by
 rintro⟨f,hf⟩;let C:=aq X;let BG:=zT (mK G);let s0:=aF X;let E:lQ _⦋0⦌:=ll .star;let T:lQ _⦋1⦌:=@mk₁ WalkingIdempotent _ .star .star false;let P:=y3 f (mg C s0);let p1:=mo f (mg C s0);let D:=mq f (mg C s0);have V:∀{a b}(y:a⟶b) w,f.app _ (zE y.op w)=C.map y.op (f.app _ w):=fun y w=>kL (f.naturality y.op) w;have a2:∀{d}(z:P _⦋d⦌),C.δ (0:Fin (d+2)) (D.app _ z).1=f.app _ (p1.app _ z):=fun z=>((kd (z5) _) z).symm;let Z:X⟶P:=pullback.lift (mF E) (lift (mF (f.app _ E)) (𝟙 X)≫bS X) (kc (fun⟨n⟩=>fun _=>by induction n using lr with|_ d=>exact(V (k7 _ _ 0) E).trans (mR (fun y:⦋d⦌⟶⦋0⦌=>C.map y.op (f.app _ E)) (lL _ _))));let L {k} (a b:Fin (k+1)) (h:a≤b):Fin 2 →o Fin (k+1):=⟨ ![a,b],fun i j q=>by fin_cases i<;>fin_cases j<;>first|exact z9|exact h|cases q⟩;let Q {k} (a b c:Fin (k+1)) (h1:a≤b) (h2:b≤c):Fin 3 →o Fin (k+1):=⟨ ![a,b,c],fun i j q=>by fin_cases i<;>fin_cases j<;>first|exact z9|exact h1|exact h2|exact zH h1 h2|exact mW q (by decide)⟩;have bs:∀(F:f.app _ E=s0){d}(w:lQ _⦋d⦌) (i j:Fin (d+1)) (h:i≤j),w.map (z8 h)=true->(f.app _ w).aa i j=true:=fun F {d} w i j h ht=>kk (mR ( ·.aa 0 1) (V (k3 (L i j h)) w)) ((mR (fun z=>(f.app _ z).aa 0 1) (ext₁ rfl rfl ht:zE (k3 (L i j h)).op w=lQ.σ 0 E)).trans ((mR ( ·.aa 0 1) (V (lG (0:Fin 1)) E)).trans (by change(f.app _ E).aa 0 0=true;rw[F];rfl)))
 have cs:∀{d}(w:lQ _⦋d⦌) (i j:Fin (d+1)) (h:i≤j),w.map (z8 h)=false->(f.app _ w).aa i j=(f.app _ T).aa 0 1:=fun{d} w i j h ht=>kk (mR ( ·.aa 0 1) (V (k3 (L i j h)) w)) (mR (fun z=>(f.app _ z).aa 0 1) (ext₁ rfl rfl ht:zE (k3 (L i j h)).op w=T))
 by_cases cp:f.app _ E=s0∧(f.app _ T).aa 0 1=true
 · rcases cp with⟨F,ge⟩
   let cn:P⟶zT (zS Bool):=
    {app:=fun⟨n⟩=>ml fun z=>by
      induction n using lr with|_ d=>
      exact(zT (zS Bool)).map (k7 _ _ 0).op (ll ⟨(D.app _ z).1.aa 0 1⟩)
     naturality:=fun⟨wB⟩ ⟨wC⟩ θ=>kQ _ _ fun z=>by
      induction wB using lr with|_ dx=>induction wC using lr with|_ dy=>
      have c0:(D.app _ z).1.aa 1 (θ.unop.toOrderHom 0).succ=true:=(mR (fun u=>u.aa 0 (θ.unop.toOrderHom 0)) (a2 z)).trans (by cases J:((p1.app _ z).map (z8 (mx (θ.unop.toOrderHom 0))):Bool);exacts[(cs _ _ _ _ J).trans ge,bs F _ _ _ _ J])
      refine ComposableArrows.ext (fun _=>Discrete.ext ?_) fun _ _=>lL _ _
      have ep:(D.app _ (P.map θ z)).1=C.map (op (mt θ.unop)) (D.app _ z).1:=mR z6 (kL (D.naturality θ) z);change(D.app _ (P.map θ z)).1.aa 0 1=(D.app _ z).1.aa 0 1;rw[ep];change(D.app _ z).1.aa 0 (θ.unop.toOrderHom 0).succ=_;cases g:(D.app _ z).1.aa 0 1
      · exact k9 fun c=>by cases kk ((D.app _ z).1.ae 0 _ 1 c (((D.app _ z).1.ad _ _).trans c0)) g
      · exact(D.app _ z).1.ae 0 1 _ g c0}
   let lT:Δ[0]⟶P:=pullback.lift (mF E) (mF ⟨C.σ 0 s0,rfl⟩) (kc (fun⟨n⟩=>fun _=>by
    induction n using lr with|_ d=>
    exact(V (k7 _ _ 0) E).trans (by rw[F];change C.map _ s0=C.δ 0 (C.map (op (mt (k7 _ _ 0))) (C.σ 0 s0));simp only[SimplicialObject.δ,SimplicialObject.σ,<-Functor.map_comp_apply];exact mR (fun y:⦋d⦌⟶⦋0⦌=>C.map y.op s0) (lL _ _))))
   have:(zT (zS Bool)).KanComplex:=dZ;obtain⟨c,hc⟩:=(hf s0 _ this).1 cn;have dm:∀(l:Δ[0]⟶P) b,((l≫cn).app _ (mj (𝟙 ⦋0⦌))).obj 0=⟨b⟩->lq (k6 (ll ⟨b⟩)) c:=fun l b e=>by
    have:l≫cn=k6 (ll ⟨b⟩):=kK (ext₀ (e.trans (mR (fun u:zT (zS Bool) _⦋0⦌=>u.obj 0) (SSet.yonedaEquiv.apply_symm_apply (ll ⟨b⟩)).symm)));have h:=aS l hc;have e0:l≫(lp P≫c)=c:=by rw[<-z1,kX (l≫_) (𝟙 _),lU]
    rw[this,e0] at h;exact bj h
   have eF:(D.app (op ⦋0⦌) (Z.app (op ⦋0⦌) ((k6 ak).app (op ⦋0⦌) (mj (𝟙 ⦋0⦌))))).1.aa 0 1=false:=by{rw[show(k6 ak).app (op ⦋0⦌) (mj (𝟙 ⦋0⦌))=ak from SSet.yonedaEquiv.apply_symm_apply ak];exact mR (fun u:(mH C s0) _⦋0⦌=>u.1.aa 0 1) ((kd (lK (mF E) _ _) (op ⦋0⦌)) ak)}
   have eT:(D.app (op ⦋0⦌) (lT.app (op ⦋0⦌) (mj (𝟙 ⦋0⦌)))).1.aa 0 1=true:=mR (fun u:(mH C s0) _⦋0⦌=>u.1.aa 0 1) ((kd (pullback.lift_snd (f:=f) (g:=mg C s0) (mF E) (mF ⟨C.σ 0 s0,rfl⟩) _) (op ⦋0⦌)) (mj (𝟙 ⦋0⦌)));exact ec (a9 (dm lT true (Discrete.ext eT)) (bj (dm (k6 ak≫Z) false (Discrete.ext eF))))
 · let ev {k} (s:C _⦋k⦌) (B v A xX:Fin (k+1)):G:=if h:B≤v∧A≤xX∧s.aa B v=true∧(B≤A∧s.aa B A=false)∧(v≤xX∧s.aa v xX=false) then (π.app _ (s.ag 1 (L B v h.1) (L A xX h.2.1) (fun i j=>by fin_cases i<;>fin_cases j;exacts[(s.ac _).trans (av s h.2.2.1),h.2.2.1,(s.ad _ _).trans h.2.2.1,(s.ac _).trans (av s ((s.ad _ _).trans h.2.2.1))])
   (fun i=>by fin_cases i;exacts[h.2.2.2.1,h.2.2.2.2]))).map (z8 (mx 1))
   else 1
   have R:∀{k}{p q:Fin 2 →o Fin (k+1)},p 0=q 0->p 1=q 1->p=q:=fun e0 e1=>ka (fun i=>by fin_cases i;exacts[e0,e1])
   have U:∀{k}{s t:C _⦋k⦌},s=t->∀{B v A xX yT yU yV yW},B=yT->v=yU->A=yV->xX=yW->ev s B v A xX=ev t yT yU yV yW:=by rintro _ _ _ rfl _ _ _ _ _ _ _ _ rfl rfl rfl rfl;rfl
   have ar:∀{wJ xY}(y:⦋wJ⦌⟶⦋xY⦌)(s:C _⦋xY⦌){B v A xX},B≤v->A≤xX->B≤A->v≤xX->ev (C.map y.op s) B v A xX=ev s (j7 y B) (j7 y v) (j7 y A) (j7 y xX):=fun{_ _} y s {B v A xX} N J q0 q1=>by
    dsimp only[ev];by_cases g:(C.map y.op s).aa B v=true∧(C.map y.op s).aa B A=false∧(C.map y.op s).aa v xX=false
    · rw[zO ⟨N,J,g.1,⟨q0,g.2.1⟩,⟨q1,g.2.2⟩⟩,zO ⟨(j8 y) N,(j8 y) J,g.1,⟨(j8 y) q0,g.2.1⟩,⟨(j8 y) q1,g.2.2⟩⟩];exact mR (fun x=>(π.app _ x).map (z8 (mx 1))) (bc s (R rfl rfl) (R rfl rfl))
    · rw[zP fun c=>g ⟨c.2.2.1,c.2.2.2.1.2,c.2.2.2.2.2⟩,zP fun c=>g ⟨c.2.2.1,c.2.2.2.1.2,c.2.2.2.2.2⟩]
   have cF:∀{k}(s:C _⦋k⦌) a b,s.aa a a=true->a≤b∧s.aa a b=false->ev s a a b b=1:=fun s a b K I=>by
    let y:⦋1⦌⟶⦋0⦌:=lG 0;exact(zO ⟨z9,z9,K,I,I⟩).trans ((mR ( ·.map (z8 (mx 1))) ((mR (π.app _) ((@bc _ _ 1 s (L a a z9) (L b b z9) ((aG a).comp (j7 y)) ((aG b).comp (j7 y)) _ _ (fun _ _=>K) (fun _=>I) (R rfl rfl) (R rfl rfl)).trans (s.aj 1 0 y (aG a) (aG b) (fun _ _=>K) (fun _=>I)))).trans (kL (π.naturality (op y)) _))).trans ((π.app _ (s.ag 0 (aG a) (aG b) (fun _ _=>K) (fun _=>I))).map_id 0))
   have bL:∀{k}(s:C _⦋k⦌) B v H A xX w4,B≤v->v≤H->A≤xX->xX≤w4->s.aa B v=true->s.aa v H=true->B≤A∧s.aa B A=false->v≤xX∧s.aa v xX=false->H≤w4∧s.aa H w4=false->ev s v H xX w4*ev s B v A xX=ev s B H A w4:=fun s B v H A xX w4 W Y a0 a1 b0 bd I h1 h2=>by
    have cB:=s.ae _ _ _ b0 bd;have dn:∀i j,s.aa (Q B v H W Y i) (Q B v H W Y j)=true:=fun i j=>by{fin_cases i<;>fin_cases j;exacts[(s.ac _).trans (av s b0),b0,cB,(s.ad _ _).trans b0,(s.ac _).trans (av s bd),bd,(s.ad _ _).trans cB,(s.ad _ _).trans bd,(s.ac _).trans (av s ((s.ad _ _).trans bd))]}
    have dp:∀i,Q B v H W Y i≤Q A xX w4 a0 a1 i∧s.aa (Q B v H W Y i) (Q A xX w4 a0 a1 i)=false:=fun i=>by fin_cases i;exacts[I,h1,h2]
    let τ:=π.app _ (s.ag 2 (Q B v H W Y) (Q A xX w4 a0 a1) dn dp);have ed:∀(r:Fin 3){wY wO v6 wT},(g:wY≤wO∧v6≤wT∧s.aa wY wO=true∧(wY≤v6∧s.aa wY v6=false)∧(wO≤wT∧s.aa wO wT=false))->L wY wO g.1=(Q B v H W Y).comp (j7 (lF r))->L v6 wT g.2.1=(Q A xX w4 a0 a1).comp (j7 (lF r))->ev s wY wO v6 wT=(BG.δ r τ).map (z8 (mx 1)):=fun r {wY wO v6 wT} g ea eb=>(zO g).trans (mR ( ·.map (z8 (mx 1))) ((mR (π.app _) ((d4 s ea eb).trans (s.aj _ _ (lF r) _ _ dn dp))).trans (kL (π.naturality (lF r).op) _)))
    rw[ed 0 ⟨Y,a1,bd,h1,h2⟩ (R rfl rfl) (R rfl rfl),ed 2 ⟨W,a0,b0,I,h1⟩ (R rfl rfl) (R rfl rfl),ed 1 ⟨W.trans Y,a0.trans a1,cB,I,h2⟩ (R rfl rfl) (R rfl rfl)];exact(τ.map_comp (z8 (mx 1)) (z8 (my 1))).symm
   have dd:∀(F:f.app _ E=s0)(w:lQ _⦋2⦌),(w.map (z8 (mx 1))=false->ev (f.app _ w) 0 0 1 2=1)∧(w.map (z8 (mx 1))=true->w.map (z8 (my 1))=false->ev (f.app _ w) 0 1 2 2=1):=fun F w=>by
    have ge:(f.app _ T).aa 0 1=false:=k9 fun g=>cp ⟨F,g⟩;have dl:∀(r:Fin 2) v A,0≤v->A≤2->0≤A->v≤2->w=lQ.σ r T->(j7 (lG r)) 0=0->(j7 (lG r)) v=0->(j7 (lG r)) A=1->(j7 (lG r)) 2=1->ev (f.app _ w) 0 v A 2=1:=fun r v A N J q0 q1 hw d0 d1 d2 d3=>((U ((mR (f.app _) hw).trans (V (lG r) T)) rfl rfl rfl rfl).trans (ar (lG r) (f.app _ T) N J q0 q1)).trans ((U rfl d0 d1 d2 d3).trans (cF _ 0 1 (bs F T 0 0 z9 (T.map_id 0)) ⟨mx 1,ge⟩));refine⟨fun b2=>?_,fun b2 b3=>dl 0 1 2 (mx 1) z9 (mx 2) (my 1) (ext₂ rfl rfl rfl b2 b3) rfl rfl rfl rfl⟩
    cases b3:w.map (z8 (my 1))
    · let S (m:ℕ):lQ _⦋m⦌:={obj:=fun _=>.star,map:=fun{a b} _=>if a=b then true else false,map_id:=fun _=>zM rfl,map_comp:=fun{a b c} r1 r2=>by by_cases e1:a=b<;>by_cases e2:b=c<;>by_cases e3:a=c<;>simp only[e1,e2,e3,↓reduceIte];exacts[rfl,mG (e3 (e1.trans e2)),mG (e2 (e1.symm.trans e3)),rfl,mG (e1 (e3.trans e2.symm)),rfl,mG (e1 (mD r1.le (e3▸r2.le))),rfl]};have s3:∀j:Fin 3,(f.app _ (S 3)).aa 0 j.succ=false:=fun j=>(cs (S 3) 0 j.succ (mx _) rfl).trans ge;have ds:=bs F (S 3) 0 0 z9 rfl;have df:∀r:Fin 3,ev (f.app _ (S 3)) 0 0 ((j7 (lF r.succ)) 1) ((j7 (lF r.succ)) 2)=ev (f.app _ (S 2)) 0 0 1 2:=fun r=>by
       have dr:S 2=lQ.δ r.succ (S 3):=ext₂ rfl rfl rfl (by fin_cases r<;>rfl) (by fin_cases r<;>rfl);exact((U ((mR (f.app _) dr).trans (V (lF r.succ) (S 3))) rfl rfl rfl rfl).trans ((ar (lF r.succ) _ z9 (my 1) (mx 1) (mx 2)).trans (U rfl rfl rfl rfl rfl))).symm
      have hm:=kk (zQ (·*·) (df 0) (df 2)) ((bL (f.app _ (S 3)) 0 0 0 1 2 3 z9 z9 (by simp) (my 2) ds ds ⟨mx _,s3 0⟩ ⟨mx _,s3 1⟩ ⟨mx _,s3 2⟩).trans (df 1));exact(U (mR (f.app _) (ext₂ rfl rfl rfl b2 b3:w=S 2)) rfl rfl rfl rfl).trans (mul_eq_left.mp hm)
    · exact dl 1 0 1 z9 (my 1) (mx 1) (mx 2) (ext₂ rfl rfl rfl b2 b3) rfl rfl rfl rfl
   have cd:∀{d}(z:P _⦋d⦌),(D.app _ z).1.aa 0 0=true:=fun z=>((D.app _ z).1.ac 0).trans (mR (fun u:C _⦋0⦌=>u.ab 0) (D.app _ z).2);have b1:∀{d}(s:C _⦋d+1⦌){a b:Fin (d+1)},a≤b->s.aa 0 a.succ=false->s.aa 0 b.succ=false:=fun{_} s {_ _} h N=>k9 fun c=>by cases (s.af 0 _ _ (mx _) (kT h) c).symm.trans N
   have ai:∀{d}(s:C _⦋d+1⦌){a b:Fin (d+1)},s.aa 0 a.succ=true->s.aa 0 b.succ=false->s.aa a.succ b.succ=false:=fun{_} s {_ _} N J=>k9 fun c=>by cases kk (s.ae 0 _ _ N c) J
   let μ {d} (z:P _⦋d⦌) (i j:Fin (d+1)):G:=if(D.app _ z).1.aa 0 i.succ=false then ev (D.app _ z).1 0 0 i.succ j.succ else if(D.app _ z).1.aa 0 j.succ=false then (ev (D.app _ z).1 0 i.succ j.succ j.succ)⁻¹ else 1;let dq:P⟶BG:=
    {app:=fun⟨n⟩=>ml fun z=>by
      induction n using lr with|_ d=>
      refine{obj:=fun _=>mf G,map:=fun{i j} _=>μ z i j,map_id:=fun i=>(if g:(D.app _ z).1.aa 0 i.succ=false then (zM g).trans (cF _ 0 i.succ (cd z) ⟨mx _,g⟩) else (zN g).trans (zN g)),map_comp:=fun{i j k} r1 r2=>?_}
      let s:=(D.app _ z).1;let y:⦋2⦌⟶⦋d⦌:=k3 (Q i j k r1.le r2.le);let w2:=zE y.op (p1.app _ z);change(if s.aa 0 i.succ=false then ev s 0 0 i.succ k.succ else if s.aa 0 k.succ=false then (ev s 0 i.succ k.succ k.succ)⁻¹ else 1)=(if s.aa 0 j.succ=false then ev s 0 0 j.succ k.succ else if s.aa 0 k.succ=false then (ev s 0 j.succ k.succ k.succ)⁻¹ else 1)*(if s.aa 0 i.succ=false then ev s 0 0 i.succ j.succ else if s.aa 0 j.succ=false then (ev s 0 i.succ j.succ j.succ)⁻¹ else 1)
      have pw:∀(B v A xX:Fin 3),B≤v->A≤xX->B≤A->v≤xX->ev s (j7 y B).succ (j7 y v).succ (j7 y A).succ (j7 y xX).succ=ev (f.app _ w2) B v A xX:=fun B v A xX N J q0 q1=>((U ((V y _).trans (mR (C.map (op y)) (a2 z).symm)) rfl rfl rfl rfl).trans ((ar y _ N J q0 q1).trans (ar (lF (0:Fin (d+2))) s ((j8 y) N) ((j8 y) J) ((j8 y) q0) ((j8 y) q1)))).symm;by_cases hi:s.aa 0 i.succ=false
      · simp only[hi,b1 s r1.le hi,b1 s (r1.le.trans r2.le) hi,if_true]
        exact(bL s 0 0 0 i.succ j.succ k.succ z9 z9 (kT r1.le) (kT r2.le) (cd z) (cd z) ⟨mx _,hi⟩ ⟨mx _,b1 s r1.le hi⟩ ⟨mx _,b1 s (r1.le.trans r2.le) hi⟩).symm
      · have M:=Bool.eq_true_of_not_eq_false hi;simp only[zN hi]
        have F:f.app _ E=s0:=(en (f.app _ E)).resolve_left fun h=>by{cases kk (av s ((s.ad _ _).trans M)) ((mR (fun u:C _⦋d⦌=>u.ab i) (a2 z)).trans (kk (mR (fun u:C _⦋0⦌=>u.ab 0) (V (k7 ⦋0⦌ ⦋d⦌ i) (p1.app _ z))) ((mR (fun u:C _⦋0⦌=>u.ab 0) (mR (f.app _) (ext₀ rfl:zE (op (k7 ⦋0⦌ ⦋d⦌ i)) (p1.app _ z)=E))).trans (mR (fun u:C _⦋0⦌=>u.ab 0) h))))}
        by_cases hj:s.aa 0 j.succ=false
        · have O:=b1 s r2.le hj;simp only[hj,O,if_true]
          have wf:(w2.map (z8 (mx 1)):Bool)=false:=k9 fun c=>by cases kk ((mR (fun u:C _⦋d⦌=>u.aa i j) (a2 z)).trans (bs F _ i j r1.le c)) (ai s M hj)
          have c1:=bL s 0 0 i.succ j.succ k.succ k.succ z9 (mx _) (kT r2.le) z9 (cd z) M ⟨mx _,hj⟩ ⟨mx _,O⟩ ⟨kT (r1.le.trans r2.le),ai s M O⟩;have c2:=bL s 0 i.succ i.succ j.succ j.succ k.succ (mx _) z9 z9 (kT r2.le) M ((s.ac _).trans (av s ((s.ad _ _).trans M))) ⟨mx _,hj⟩ ⟨kT r1.le,ai s M hj⟩ ⟨kT (r1.le.trans r2.le),ai s M O⟩;have e2:ev s i.succ i.succ j.succ k.succ=1:=(pw 0 0 1 2 z9 (my 1) (mx 1) (mx 2)).trans ((dd F w2).1 wf);rw[e2,one_mul] at c2;exact eq_mul_inv_of_mul_eq (inv_mul_eq_of_eq_mul (c1.trans c2.symm).symm)
        · have cA:=Bool.eq_true_of_not_eq_false hj;simp only[zN hj]
          by_cases O:s.aa 0 k.succ=false
          · simp only[O,if_true,y1];congr 1
            have c3:=s.ae _ _ _ ((s.ad _ _).trans M) cA;have ek:(w2.map (z8 (mx 1)):Bool)=true:=Bool.eq_true_of_not_eq_false fun g=>cp ⟨F,kk ((mR (fun u:C _⦋d⦌=>u.aa i j) (a2 z)).trans (cs (p1.app _ z) i j r1.le g)) c3⟩;have el:(w2.map (z8 (my 1)):Bool)=false:=k9 fun c=>by cases kk ((mR (fun u:C _⦋d⦌=>u.aa j k) (a2 z)).trans (bs F _ j k r2.le c)) (ai s cA O)
            have c1:=bL s 0 i.succ j.succ k.succ k.succ k.succ (mx _) (kT r1.le) z9 z9 M c3 ⟨mx _,O⟩ ⟨kT (r1.le.trans r2.le),ai s M O⟩ ⟨kT r2.le,ai s cA O⟩;have e1:ev s i.succ j.succ k.succ k.succ=1:=(pw 0 1 2 2 (mx 1) z9 (mx 2) (my 1)).trans ((dd F w2).2 ek el);rw[e1,one_mul] at c1;exact c1
          · simp only[zN O,y1]
     naturality:=fun⟨wB⟩ ⟨wC⟩ θ=>kQ _ _ fun z=>by
      induction wB using lr with|_ dx=>induction wC using lr with|_ dy=>
      refine Functor.hext (fun _=>rfl) fun i j h=>heq_of_eq (by
      have K:(D.app _ (P.map θ z)).1=C.map (op (mt θ.unop)) (D.app _ z).1:=mR z6 (kL (D.naturality θ) z);have g1:(D.app _ (P.map θ z)).1.aa 0 i.succ=(D.app _ z).1.aa 0 (θ.unop.toOrderHom i).succ:=by rw[K];rfl
      have g2:(D.app _ (P.map θ z)).1.aa 0 j.succ=(D.app _ z).1.aa 0 (θ.unop.toOrderHom j).succ:=by rw[K];rfl
      change μ (P.map θ z) i j=μ z (θ.unop.toOrderHom i) (θ.unop.toOrderHom j);dsimp only[μ];rw[g1,g2];split_ifs
      · exact(U K rfl rfl rfl rfl).trans (ar (mt θ.unop) _ z9 (kT h.le) (mx _) (mx _))
      · exact mR Inv.inv ((U K rfl rfl rfl rfl).trans (ar (mt θ.unop) _ (mx _) z9 (mx _) (kT h.le)))
      · rfl)}
   have dR:Z≫dq=π:=kc (fun⟨n⟩=>fun x=>by
    induction n using lr with|_ d=>
    refine Functor.hext (fun _=>rfl) fun i j h=>heq_of_eq (by
    have K:(D.app _ (Z.app _ x)).1=a7 (C.map (k7 _ _ 0).op (f.app _ E)) x:=mR z6 ((kd (pullback.lift_snd (f:=f) (g:=mg C s0) (mF E) _ _) (op ⦋d⦌)) x);change μ (Z.app (op ⦋d⦌) x) i j=(π.app (op ⦋d⦌) x).map h;dsimp only[μ];rw[zM (show(D.app _ (Z.app _ x)).1.aa 0 i.succ=false by rw[K];rfl),U K rfl rfl rfl rfl];refine(zO ⟨z9,kT h.le,rfl,⟨mx _,rfl⟩,⟨mx _,rfl⟩⟩).trans ?_;refine zZ (b:=(π.app _ (X.map (op (k3 (L i j h.le):⦋1⦌⟶⦋d⦌)) x)).map (z8 (mx 1))) (mR (fun u:⦋1⦌⟶⦋d⦌=>(π.app _ (X.map u.op x)).map (z8 (mx 1))) (SimplexCategory.Hom.ext _ _ (R rfl rfl))) (mR ( ·.map (z8 (mx 1))) (kL (π.naturality (op (k3 (L i j h.le):⦋1⦌⟶⦋d⦌))) x))))
   have:BG.KanComplex:=eC;obtain⟨c,hc⟩:=(hf s0 BG this).1 dq;have I:=aS Z hc;rw[dR,<-z1,kX (Z≫_) (isTerminalObj₀.from X)] at I;exact eg c (bj I)
def az:Fin 7->Fin 7×Fin 7×Fin 7
 | 0=>(0,0,2)
 | 1=>(2,2,3)
 | 2=>(1,1,4)
 | 3=>(0,1,5)
 | 4=>(3,0,6)
 | 5=>(4,1,6)
 | 6=>(5,5,6)
def bH:Fin 7->Fin 7->ℤ
 | 0=> ![2,0, -1,0,0,0,0]
 | 1=> ![0,0,2, -1,0,0,0]
 | 2=> ![0,2,0,0, -1,0,0]
 | 3=> ![1,1,0,0,0, -1,0]
 | 4=> ![1,0,0,1,0,0, -1]
 | 5=> ![0,1,0,0,1,0, -1]
 | 6=> ![0,0,0,0,0,2, -1]
def b4:Fin 7->Fin 7->ℤ
 | 0=> ![ -2, -1, -2,6, -1, -2,3]
 | 1=> ![ -4, -2, -3,10, -2, -3,5]
 | 2=> ![ -5, -2, -4,12, -2, -4,6]
 | 3=> ![ -10, -5, -8,24, -4, -8,12]
 | 4=> ![ -8, -4, -7,20, -4, -6,10]
 | 5=> ![ -6, -3, -5,15, -3, -5,8]
 | 6=> ![ -12, -6, -10,30, -6, -10,15]
lemma fC:(∀i j:Fin 7,(∑ k:Fin 7,bH i k*b4 k j)=if i=j then 1 else 0)∧(∀i j:Fin 7,(∑ k:Fin 7,b4 i k*bH k j)=if i=j then 1 else 0):=by
 constructor<;>intro i j<;>fin_cases i<;>fin_cases j <;>
  simp[Fin.sum_univ_succ,bH,b4]
inductive bf (n:ℕ):Type
 | pt:bf n
 | ao (j:Fin 7) (α:Fin (n+1) →o Fin 2)
  (h0:α 0=0) (h1:α (last n)=1):bf n
 | ap (k:Fin 7) (α:Fin (n+1) →o Fin 3)
  (h0:α 0=0) (h1:∃i,α i=1) (h2:α (last n)=2):bf n
def aJ{m n:ℕ}(l:Fin (m+1) →o Fin (n+1)):bf n->bf m
 | .pt=>.pt
 | .ao j α _ _=>
  let β:=α.comp l
  if h:β 0=0∧β (last m)=1 then .ao j β h.1 h.2 else .pt
 | .ap k α _ _ _=>
  let β:=α.comp l;let g:=az k
  if h02:β 0=0∧β (last m)=2 then if h1:∃i:Fin (m+1),β i=1 then .ap k β h02.1 h1 h02.2
   else .ao g.2.2 ⟨fun i=>if β i=0 then 0 else 1,fun a b e=>by
    have:=β.monotone e;dsimp;split_ifs with f d d
    · exact mU 0
    · exact mx 1
    · exact mG (f (mD (d▸this) (mx _)))
    · exact mU 1⟩ (zM h02.1) (zN (by rw[h02.2];exact fun c=>by cases c))
  else if h01:β 0=0∧β (last m)=1 then .ao g.1 ⟨fun i=>if β i=0 then 0 else 1,fun a b e=>by
    have:=β.monotone e;dsimp;split_ifs with f d d
    · exact mU 0
    · exact mx 1
    · exact mG (f (mD (d▸this) (mx _)))
    · exact mU 1⟩ (zM h01.1) (zN (by rw[h01.2];exact fun c=>by cases c))
  else if xA:β 0=1∧β (last m)=2 then .ao g.2.1 ⟨fun i=>if β i=1 then 0 else 1,fun a b e=>by
    have:=β.monotone e;dsimp;split_ifs with f d d
    · exact mU 0
    · exact mx 1
    · exact mG (f (mD (d▸this) (xA.1▸β.monotone (mx a))))
    · exact mU 1⟩ (zM xA.1) (zN (by rw[xA.2];exact fun c=>by cases c))
  else .pt
lemma hJ(n:ℕ)(s:bf n):aJ mv s=s:=by
 cases s with
 | pt=>rfl
 | ao j α h0 h1=>dsimp only[aJ];rw[zO (show(α.comp mv) 0=0∧(α.comp mv) (last n)=1 from⟨h0,h1⟩)];rfl
 | ap k α h0 h1 h2=>dsimp only[aJ];rw[zO (show(α.comp mv) 0=0∧(α.comp mv) (last n)=2 from⟨h0,h2⟩),zO (show ∃i,(α.comp mv) i=1 from h1)];rfl
lemma gO{l m n:ℕ}(g:Fin (l+1) →o Fin (m+1))(f:Fin (m+1) →o Fin (n+1))(s:bf n):aJ g (aJ f s)=aJ (f.comp g) s:=by
 have O:∀v:Fin 2,v=0∨v=1:=fun v=>by{fin_cases v;exacts[mX rfl,mY rfl]}
 have w:∀v:Fin 3,v=0∨v=1∨v=2:=fun v=>by{fin_cases v;exacts[mX rfl,mY (mX rfl),mY (mY rfl)]}
 cases s with
 | pt=>rfl
 | ao j α h0 h1=>
  dsimp only[aJ];by_cases F:(α.comp f) 0=0∧(α.comp f) (last m)=1
  · rw[zO F];dsimp only[aJ];by_cases z:((α.comp f).comp g) 0=0∧((α.comp f).comp g) (last l)=1
    · rw[zO z,zO (show(α.comp (f.comp g)) 0=0∧(α.comp (f.comp g)) (last l)=1 from z)];rfl
    · rw[zP z,zP (show ¬((α.comp (f.comp g)) 0=0∧(α.comp (f.comp g)) (last l)=1) from z)]
  · rw[zP F];dsimp only[aJ];rw[zP];rintro⟨a,b⟩;apply F;exact⟨mD (a▸α.monotone (f.monotone (mx _))) (mx _),mD (my _) (b▸α.monotone (f.monotone (my _)))⟩
 | ap k α h0 h1 h2=>
  dsimp only[aJ];let e:=α.comp f;let d:=α.comp (f.comp g);have A:e 0≤d 0:=α.monotone (f.monotone (mx _));have B:d (last l)≤e (last m):=α.monotone (f.monotone (my _));have Q:d 0≤d (last l):=d.monotone (mx _);have P:e 0≤e (last m):=e.monotone (mx _);by_cases p:e 0=0∧e (last m)=2
  · rw[zO p];by_cases D:∃i,e i=1
    · rw[zO D];rfl
    · rw[zP D];dsimp only[aJ];have h:∀a,d a≠1:=fun a c=>D ⟨g a,c⟩;by_cases r:d 0=0∧d (last l)=2
      · rw[zO (by change(if d 0=0 then (0:Fin 2) else 1)=0∧(if d (last l)=0 then (0:Fin 2) else 1)=1;rw[r.1,r.2];simp),zO r,zP fun⟨a,N⟩=>h a N];rfl
      · rw[zP r]
        have I:¬(d 0=0∧d (last l)=1):=fun c=>h _ c.2;have J:¬(d 0=1∧d (last l)=2):=fun c=>h _ c.1;rw[zP I,zP J,zP];rintro⟨u,v⟩;rcases w (d 0) with e0|e0|e0 <;>
         rcases w (d (last l)) with el|el|el
        · change(if d (last l)=0 then (0:Fin 2) else 1)=1 at v;rw[el] at v;cases v
        · exact h _ el
        · exact r ⟨e0,el⟩
        · exact h _ e0
        · exact h _ e0
        · exact h _ e0
        · change(if d 0=0 then (0:Fin 2) else 1)=0 at u;rw[e0] at u;cases u
        · exact h _ el
        · change(if d 0=0 then (0:Fin 2) else 1)=0 at u;rw[e0] at u;cases u
  · rw[zP p];have M:¬(d 0=0∧d (last l)=2):=fun⟨u,v⟩=>p ⟨mD (u▸A) (mx _),mD (my _) (v▸B)⟩;rw[zP M];by_cases x:e 0=0∧e (last m)=1
    · rw[zO x];dsimp only[aJ];have H:∀a,(d a).1≤1:=fun a=>by{have:d a≤e (last m):=α.monotone (f.monotone (my _));rw[x.2] at this;exact this}
      have C:¬(d 0=1∧d (last l)=2):=fun⟨_,v⟩=>by{have:=H (last l);rw[v] at this;omega}
      rw[zP C];by_cases q:d 0=0∧d (last l)=1
      · rw[zO q,zO (by change(if d 0=0 then (0:Fin 2) else 1)=0∧(if d (last l)=0 then (0:Fin 2) else 1)=1;rw[q.1,q.2];simp)];rfl
      · rw[zP q,zP];rintro⟨u,v⟩;apply q;change(if d 0=0 then (0:Fin 2) else 1)=0 at u;change(if d (last l)=0 then (0:Fin 2) else 1)=1 at v;have E:d 0=0:=by by_contra c;rw[zN c] at u;exact mW u (by omega)
        have G:d (last l)≠0:=fun c=>by rw[zM c] at v;exact mW v (by omega)
        exact⟨E,mT (by have:=H (last l);have:=l6 G;omega)⟩
    · rw[zP x];have L:¬(d 0=0∧d (last l)=1):=fun⟨u,v⟩=>by
       have e0:e 0=0:=mD (u▸A) (mx _);have:(1:Fin 3)≤e (last m):=v▸B;rcases w (e (last m)) with el|el|el
       · rw[el] at this;exact mW this (by omega)
       · exact x ⟨e0,el⟩
       · exact p ⟨e0,el⟩
      rw[zP L];by_cases y:e 0=1∧e (last m)=2
      · rw[zO y];dsimp only[aJ];have K:∀a,1≤(d a).1:=fun a=>by{have:e 0≤d a:=α.monotone (f.monotone (mx _));rw[y.1] at this;exact this}
        by_cases t:d 0=1∧d (last l)=2
        · rw[zO t,zO (by change(if d 0=1 then (0:Fin 2) else 1)=0∧(if d (last l)=1 then (0:Fin 2) else 1)=1;rw[t.1,t.2];simp)];rfl
        · rw[zP t,zP];rintro⟨u,v⟩;apply t;change(if d 0=1 then (0:Fin 2) else 1)=0 at u;change(if d (last l)=1 then (0:Fin 2) else 1)=1 at v;have E:d 0=1:=by by_contra c;rw[zN c] at u;exact mW u (by omega)
          have G:d (last l)≠1:=fun c=>by rw[zM c] at v;exact mW v (by omega)
          exact⟨E,mT (by
           have:=K (last l);have:=(d (last l)).2;have:=l6 G;change _<3 at* ;omega)⟩
      · rw[zP y];dsimp[aJ];have C:¬(d 0=1∧d (last l)=2):=fun⟨u,v⟩=>by
         have el:e (last m)=2:=mD (my _) (v▸B);have:e 0≤1:=u▸A;rcases w (e 0) with e0|e0|e0
         · exact p ⟨e0,el⟩
         · exact y ⟨e0,el⟩
         · rw[e0] at this;exact mW this (by omega)
        rw[zP C]
def ax:mP where
 obj n:=bf n.unop.len
 map θ:=ml (aJ θ.unop.toOrderHom)
 map_id n:=kQ _ _ (hJ n.unop.len)
 map_comp θ₁ θ₂:=kQ _ _ fun s=>(gO θ₂.unop.toOrderHom θ₁.unop.toOrderHom s).symm
lemma cZ{m n:ℕ}(a:Fin (m+1) →o Fin (n+1))(x:bf n):ax.map (zD (k3 a:⦋m⦌⟶⦋n⦌)) x=aJ a x:=rfl
lemma ej:ax.HasDimensionLT 3:=⟨fun d a=>Set.eq_univ_of_forall fun(s:bf d)=>by
 simp only[degenerate,Set.mem_range];cases s with
 | pt=>exact⟨0,by omega,k7 ⦋d⦌ ⦋0⦌ 0,bf.pt,rfl⟩
 | ao j α h0 h1=>
  exact⟨1,by omega,k3 α,bf.ao j mv rfl rfl,by
  rw[cZ];dsimp only[aJ];rw[zO (show(OrderHom.id.comp α) 0=0∧(OrderHom.id.comp α) (last d)=1 from⟨h0,h1⟩)];rfl⟩
 | ap k α h0 h1 h2=>
  exact⟨2,by omega,k3 α,bf.ap k mv rfl ⟨1,rfl⟩ rfl,by
  rw[cZ];dsimp only[aJ];rw[zO (show(OrderHom.id.comp α) 0=0∧(OrderHom.id.comp α) (last d)=2 from⟨h0,h2⟩),zO (show ∃i,(OrderHom.id.comp α) i=1 from h1)];rfl⟩⟩
instance:ax.HasDimensionLT 3:=ej
instance:ax.Finite:=by
 have:∀n,Finite (ax _⦋n⦌):=fun n=>Finite.of_injective (β:=Unit⊕(Fin 7×(Fin (n+1)->Fin 2))⊕(Fin 7×(Fin (n+1)->Fin 3))) (fun | .pt=>.inl ()|.ao j α _ _=>.inr (.inl (j,α))|.ap k α _ _ _=>.inr (.inr (k,α))) fun a b h=>by
  cases a<;>cases b<;>simp only[Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq,reduceCtorEq] at h
  · rfl
  · obtain⟨rfl,c⟩:=h;cases OrderHom.ext _ _ c;rfl
  · obtain⟨rfl,c⟩:=h;cases OrderHom.ext _ _ c;rfl
 exact ax.finite_of_hasDimensionLT 3 fun _ _=>inferInstance
def fU{Z:mP}(xW:Z _⦋0⦌)(e:Fin 7->Z _⦋1⦌)(τ:Fin 7->Z _⦋2⦌)(m:ℕ):bf m->Z _⦋m⦌
 | .pt=>Z.map (k7 ⦋m⦌ ⦋0⦌ 0).op xW
 | .ao j α _ _=>Z.map (zD (k3 α:⦋m⦌⟶⦋1⦌)) (e j)
 | .ap k α _ _ _=>Z.map (zD (k3 α:⦋m⦌⟶⦋2⦌)) (τ k)
lemma j5{α}[zU α]{β:α →o Fin 3}(c:Fin 3)(h:c=0∨∀i,c≤β i):Monotone (fun i=>if β i=c then (0:Fin 2) else 1):=fun a b e=>by
 have yM:=β.monotone e;dsimp;by_cases fa:β a=c<;>by_cases fb:β b=c<;>simp only[fa,fb, ↓reduceIte];exacts[z9,mx 1,absurd (by rcases h with rfl|h1;exacts[mD (fb▸yM) (mx _),mD (fb▸yM) (h1 a)]) fa,z9]
def dk{Z:mP}(xW:Z _⦋0⦌)(e:Fin 7->Z _⦋1⦌)(B:∀j,Z.δ 1 (e j)=xW)(w:∀j,Z.δ 0 (e j)=xW)(m:Fin 7->Z _⦋2⦌)(p:∀k,Z.δ 2 (m k)=e (az k).1)(y:∀k,Z.δ 0 (m k)=e (az k).2.1)(D:∀k,Z.δ 1 (m k)=e (az k).2.2):ax⟶Z where
 app n:=ml (fU xW e m n.unop.len)
 naturality:=fun⟨wB⟩ ⟨wC⟩ θ=>kQ _ _ fun s=>by
  induction wB using lr with|_ z=>
  induction wC using lr with|_ l=>
  cases s with
  | pt=>exact(mR (fun f:⦋l⦌⟶⦋0⦌=>Z.map f.op xW) (lL _ _)).trans (kL (Z.map_comp _ θ) xW)
  | ao j α a0 a1=>
   let b:=α.comp θ.unop.toOrderHom;refine(?_:fU xW e m l (if g:b 0=0∧b (last l)=1 then .ao j b g.1 g.2 else .pt)=_).trans (kL (Z.map_comp (op (k3 α:⦋z⦌⟶⦋1⦌)) θ) (e j))
   split_ifs with g; · rfl
   symm;by_cases C:b 0=0
   · have H:b (last l)=0:=by generalize h:b (last l)=u;fin_cases u;exacts[rfl,mW ⟨C,h⟩ g]
     rw[show op (k3 α:⦋z⦌⟶⦋1⦌)≫θ=(k7 ⦋l⦌ ⦋0⦌ 0≫lF 1).op from congrArg zD (kb (fun a=>mT (eq_zero_of_le_zero (show(b a).1≤0 by have q:b a≤b (last l):=b.monotone (my a);rw[H] at q;exact q)))),op_comp,Z.map_comp];exact mR _ (B j)
   · rw[show op (k3 α:⦋z⦌⟶⦋1⦌)≫θ=(k7 ⦋l⦌ ⦋0⦌ 0≫lF 0).op from congrArg zD (kb (fun a=>Fin.ext (by have h0:(b 0).1≠0:=l6 C;have yM:(b 0).1≤(b a).1:=b.monotone (mx a);have:(b a).1<2:=(b a).2;change(b a).1=1;omega))),op_comp,Z.map_comp];exact mR _ (w j)
  | ap k α a0 a1 a2=>
   let b:=α.comp θ.unop.toOrderHom;have x:∀(r:Fin 3)(c:Fin 3)(J:c=0∨∀i,c≤b i){j} (o:Z.δ r (m k)=e j),(∀a,r.succAbove (if b a=c then 0 else 1)=b a)->Z.map (k3 ⟨fun i=>if b i=c then (0:Fin 2) else 1,j5 c J⟩:⦋l⦌⟶⦋1⦌).op (e j)=Z.map (op (k3 b:⦋l⦌⟶⦋2⦌)) (m k):=fun r c _ {j} o I=>by{rw[<-o];change Z.map _ (Z.map (lF r).op _)=_;rw[<-z3,<-Z.map_comp,<-op_comp];exact mR (fun f:⦋l⦌⟶⦋2⦌=>Z.map f.op (m k)) (kb (I))}
   refine zZ ?_ (kL (Z.map_comp (op (k3 α:⦋z⦌⟶⦋2⦌)) θ) (m k))
   change fU xW e m l (aJ θ.unop.toOrderHom (.ap k α a0 a1 a2))=_;dsimp only[aJ];split_ifs with E G A t
   · rfl
   · exact x 1 0 (mX rfl) (D k) fun a=>by have h:=fun e=>G ⟨a,e⟩;generalize b a=u at h;fin_cases u<;>first|rfl|exact(h rfl).elim
   · exact x 2 0 (mX rfl) (p k) fun a=>by have h:(b a).1≤1:=by{have q:b a≤b (last l):=b.monotone (my a);rw[A.2] at q;exact q};generalize e:b a=u;rw[e] at h;fin_cases u;exacts[rfl,rfl,mG (by revert h;decide)]
   · exact x 0 1 (mY fun i=>t.1▸b.monotone (mx i)) (y k) fun a=>by have h:1≤(b a).1:=by{have q:b 0≤b a:=b.monotone (mx a);rw[t.1] at q;exact q};generalize e:b a=u;rw[e] at h;fin_cases u;exacts[mG (by revert h;decide),rfl,rfl]
   · have L:b 0=b (last l):=by
      have:=b.monotone (mx (last l));generalize e0:b 0=u at* ;generalize e1:b (last l)=v at*;fin_cases u<;>fin_cases v<;>first|rfl|exact(A ⟨e0,e1⟩).elim|exact(E ⟨e0,e1⟩).elim|exact(t ⟨e0,e1⟩).elim|omega
     have N:∀a,b a=b 0:=fun a=>mD (L▸b.monotone (my a)) (b.monotone (mx a))
     have F:∀v:Fin 3,Z.map (k7 ⦋0⦌ ⦋2⦌ v).op (m k)=xW:=fun v=>by
      have q:∀(r:Fin 3)(d:Fin 2){j},r.succAbove (d.succAbove 0)=v->Z.δ r (m k)=e j->Z.δ d (e j)=xW->Z.map (k7 ⦋0⦌ ⦋2⦌ v).op (m k)=xW:=fun r d {j} M o K=>by rw[show k7 ⦋0⦌ ⦋2⦌ v=lF d≫lF r from kb (fun i=>by fin_cases i;exact M.symm),op_comp,Z.map_comp];exact(mR (Z.δ d) o).trans K
      fin_cases v;exacts[q 2 1 rfl (p k) (B _),q 2 0 rfl (p k) (w _),q 0 0 rfl (y k) (w _)]
     symm;rw[show op (k3 α:⦋z⦌⟶⦋2⦌)≫θ=(k7 ⦋l⦌ ⦋0⦌ 0≫k7 ⦋0⦌ ⦋2⦌ (b 0)).op from congrArg zD (kb N),op_comp,Z.map_comp,z3,F];rfl
def dN:mE (Fin 5):=swap 0 1*swap 2 3*(swap 1 2*swap 3 4)
def gu:mE (Fin 5):=swap 0 2*swap 2 3
def cL:Fin 7->mE (Fin 5)
 | 0=>dN
 | 1=>gu
 | 2=>dN*dN
 | 3=>dN*dN*(dN*dN)
 | 4=>gu*gu
 | 5=>gu*dN
 | 6=>1
lemma iQ(k:Fin 7):cL (az k).2.1*cL (az k).1=cL (az k).2.2:=by
 fin_cases k<;>exact Equiv.ext fun x=>by fin_cases x<;>rfl
def eY:ax⟶zT (mK (mE (Fin 5))):=
 let pt:=mf (mE (Fin 5))
 dk (ll pt)
  (fun j=>mk₁ (X₀:=pt) (X₁:=pt) (cL j))
  (fun _=>ext₀ rfl) (fun _=>ext₀ rfl)
  (fun k=>mk₂ (X₀:=pt) (X₁:=pt) (X₂:=pt)
   (cL (az k).1) (cL (az k).2.1))
  (fun _=>ext₁ rfl rfl rfl) (fun _=>ext₁ rfl rfl rfl)
  (fun k=>ext₁ rfl rfl (iQ k))
lemma ja:(show mE (Fin 5) from (eY.app (op ⦋1⦌) (.ao 0 mv rfl rfl)).map' 0 1)≠1:=fun c=>by
  let BG:mP:=zT (mK (mE (Fin 5)));let a:BG _⦋1⦌:=mk₁ (X₀:=mf _) (X₁:=mf _) (cL 0);have b:(show mE (Fin 5) from (eY.app (op ⦋1⦌) (.ao 0 mv rfl rfl)).map' 0 1)=cL 0:=(mR (fun z:BG _⦋1⦌=>(show mE (Fin 5) from z.map' 0 1)) (kL (BG.map_id _) a));exact mW (mR (fun u:mE (Fin 5)=>u 0) (kk b c)) (by decide)
lemma ft{K:mP}{n:ℕ}(i:Fin (n+1))(j:Fin (n+2))(h:lF j≫lG i=𝟙 ⦋n⦌)(x:K _⦋n⦌):K.δ j (K.σ i x)=x:=kk (kL (K.map_comp _ _) x)
  ((mR (fun g=>K.map g.op x) h).trans (kL (K.map_id _) x))
lemma g4:¬lq eY (mF (ll (mf (mE (Fin 5))))):=by
 rintro⟨H,r,s⟩;let G:=mE (Fin 5);let BG:mP:=zT (mK G);let B:ax⟶BG:=eY;let e:ax _⦋1⦌:=.ao 0 mv rfl rfl;let h:G:=(H.app (op ⦋1⦌) (.pt,mj (𝟙 ⦋1⦌))).map' 0 1;have l:∀(u:BG _⦋2⦌),(show G from u.map' 1 2 (mC 1) (mU 2))*(show G from u.map' 0 1 (mz 1) (mC 1))=(show G from u.map' 0 2 (mz 2) (mU 2)):=fun u=>(u.map'_comp 0 1 2).symm;let b:(ax⊗Δ[1]) _⦋2⦌:=(ax.map (lG (1:Fin 2)).op e,mj (k3 ⟨ ![0,0,1],fun i j g=>by fin_cases i<;>fin_cases j<;>simp at g ⊢ ⟩));let pB:(ax⊗Δ[1]) _⦋2⦌:=(ax.map (lG (0:Fin 2)).op e,mj (k3 ⟨ ![0,1,1],fun i j g=>by fin_cases i<;>fin_cases j<;>simp at g ⊢ ⟩));have a:∀(k:Fin 3) (x:(ax⊗Δ[1]) _⦋2⦌),(show G from (H.app (op ⦋2⦌) x).map' (if k=0 then 1 else 0) (if k=2 then 1 else 2) (by fin_cases k<;>simp) (by fin_cases k<;>simp))=(show G from (H.app (op ⦋1⦌) ((ax⊗Δ[1]).δ k x)).map' 0 1):=fun k x=>by{have:=kL (H.naturality (lF k).op) x;fin_cases k<;>exact(mR (fun z:BG _⦋1⦌=>(show G from z.map' 0 1)) this).symm}
 have m:((ax⊗Δ[1]).δ (2:Fin 3) b)=ι₀.app (op ⦋1⦌) e:=mQ (ft (K:=ax) 1 2 (kb (fun x=>by fin_cases x<;>rfl)) e)
  (lu (kb (fun i=>by fin_cases i<;>rfl)))
 have n:((ax⊗Δ[1]).δ (0:Fin 3) b)=(.pt,mj (𝟙 ⦋1⦌)):=mQ (by
  have t:ax.δ 0 e=.pt:=by
   rcases(ax.δ 0 e:bf 0) with _|⟨_,_,u,v⟩|⟨_,_,u,_,v⟩
   exacts[rfl,mG (by cases kk u v),mG (by cases kk u v)]
  exact(kL (show ax.σ (1:Fin 2)≫ax.δ (0:Fin 3)=ax.δ (0:Fin 2)≫ax.σ (0:Fin 1) from kk (ax.map_comp _ _) ((mR (fun f:⦋1⦌⟶⦋1⦌=>ax.map f.op) (kb (fun x=>by fin_cases x<;>rfl))).trans (ax.map_comp _ _))) e).trans (mR (ax.σ 0) t))
  (lu (kb (fun i=>by fin_cases i<;>rfl)))
 have o:(ax⊗Δ[1]).δ (1:Fin 3) b=(ax⊗Δ[1]).δ (1:Fin 3) pB:=mQ ((ft (K:=ax) 1 1 (kb (fun x=>by fin_cases x<;>rfl)) e).trans (ft (K:=ax) 0 1 (kb (fun x=>by fin_cases x<;>rfl)) e).symm)
  (lu (kb (fun i=>by fin_cases i<;>rfl)))
 have q:((ax⊗Δ[1]).δ (2:Fin 3) pB)=(.pt,mj (𝟙 ⦋1⦌)):=mQ (by
  have w:ax.δ 1 e=.pt:=by
   rcases(ax.δ 1 e:bf 0) with _|⟨_,_,u,v⟩|⟨_,_,u,_,v⟩
   exacts[rfl,mG (by cases kk u v),mG (by cases kk u v)]
  exact(kL (show ax.σ (0:Fin 2)≫ax.δ (2:Fin 3)=ax.δ (1:Fin 2)≫ax.σ (0:Fin 1) from kk (ax.map_comp _ _) ((mR (fun f:⦋1⦌⟶⦋1⦌=>ax.map f.op) (kb (fun x=>by fin_cases x<;>rfl))).trans (ax.map_comp _ _))) e).trans (mR (ax.σ 0) w))
  (lu (kb (fun i=>by fin_cases i<;>rfl)))
 have p:((ax⊗Δ[1]).δ (0:Fin 3) pB)=ι₁.app (op ⦋1⦌) e:=mQ (ft (K:=ax) 0 0 (kb (fun x=>by fin_cases x<;>rfl)) e)
  (lu (kb (fun i=>by fin_cases i<;>rfl)))
 have c:=l (H.app (op ⦋2⦌) b);rw[a 0 _,a 2 _,a 1 _,n,m,o] at c;have d:=l (H.app (op ⦋2⦌) pB);rw[a 0 _,a 2 _,a 1 _,p,q] at d;have y:(show G from (H.app (op ⦋1⦌) (ι₀.app (op ⦋1⦌) e)).map' 0 1)=(show G from (B.app (op ⦋1⦌) e).map' 0 1):=mR (fun z:BG _⦋1⦌=>(show G from z.map' 0 1)) ((kd r (op ⦋1⦌)) e);have A:(show G from (H.app (op ⦋1⦌) (ι₁.app (op ⦋1⦌) e)).map' 0 1)=1:=mR (fun z:BG _⦋1⦌=>(show G from z.map' 0 1)) ((kd s (op ⦋1⦌)) e);rw[y] at c;rw[A,one_mul] at d;exact ja (mul_left_cancel (c.trans (kk d (y1 h).symm)))
def dB(K:mP)(b:K _⦋0⦌):Type:={e:K _⦋1⦌ // K.δ 1 e=b∧K.δ 0 e=b}
def bJ{K:mP}{b:K _⦋0⦌}(u v:dB K b):Prop:=∃τ:K _⦋2⦌,K.δ 2 τ=u.1∧K.δ 0 τ=K.σ 0 b∧K.δ 1 τ=v.1
lemma jo{K:mP} [K.KanComplex] (k:Fin 3) (f:∀j:Fin 3,j≠k->K _⦋1⦌) (e:∀(i j:Fin 3)(a:i<j)(b:i≠k)(hj:j≠k),K.δ ⟨i.1,by have:=j.2;omega⟩ (f j hj)=K.δ ⟨j.1-1,by have:i.1<j.1:=a;have:=j.2;omega⟩ (f i b)):
 ∃c:K _⦋2⦌,∀j hj,K.δ j c=f j hj:=by
 let g:∀j:Fin 3,j≠k->(Δ[1]⟶K):=fun j hj=>k6 (f j hj)
 have h:lD g:=fun i j b hj a=>kK (by
  rw[bO,bO,k4,k4];exact(e i j a b hj).symm)
 obtain⟨c,d⟩:=h.exists_lift_of_kanComplex;exact⟨lR c,fun j hj=>by
  have:=mR lR (d j hj);rwa[bO,k4] at this⟩
lemma dL{K:mP} [K.KanComplex] (k:Fin 4) (f:∀j:Fin 4,j≠k->K _⦋2⦌) (e:∀(i j:Fin 4)(a:i<j)(b:i≠k)(hj:j≠k),K.δ ⟨i.1,by have:=j.2;omega⟩ (f j hj)=K.δ ⟨j.1-1,by have:i.1<j.1:=a;have:=j.2;omega⟩ (f i b)):
 ∃c:K _⦋3⦌,∀j hj,K.δ j c=f j hj:=by
 let g:∀j:Fin 4,j≠k->(Δ[2]⟶K):=fun j hj=>k6 (f j hj)
 have h:lD g:=fun i j b hj a=>kK (by
  rw[bO,bO,k4,k4];exact(e i j a b hj).symm)
 obtain⟨c,d⟩:=h.exists_lift_of_kanComplex;exact⟨lR c,fun j hj=>by
  have:=mR lR (d j hj);rwa[bO,k4] at this⟩
lemma gM{K:mP}(b:K _⦋0⦌):K.δ 0 (K.σ 0 b)=b:=kL (ky (X:=K) (i:=0)) b
lemma ga{K:mP}(b:K _⦋0⦌):K.δ 1 (K.σ 0 b)=b:=kL (kz (X:=K) (i:=0)) b
def aL(K:mP)[K.KanComplex](b:K _⦋0⦌):Setoid (dB K b) where
 r:=bJ
 iseqv:=
  {refl:=fun u=>⟨K.σ 1 u.1,kL (kz (X:=K) (i:=(1:Fin 2))) u.1,(kL (show K.σ (1:Fin 2)≫K.δ (0:Fin 3)=K.δ (0:Fin 2)≫K.σ (0:Fin 1) from kk (K.map_comp _ _) ((mR (fun f:⦋1⦌⟶⦋1⦌=>K.map f.op) (kb (fun x=>by fin_cases x<;>rfl))).trans (K.map_comp _ _))) u.1).trans (mR (K.σ 0) u.2.2),kL (ky (X:=K) (i:=1)) u.1⟩
   symm:=fun{u v} ⟨τ,h2,h0,h1⟩=>by
    have c:∀j:Fin 3,K.δ j (K.σ 0 (K.σ 0 b))=K.σ 0 b:=fun j=>by
     fin_cases j
     · exact kL (ky (X:=K) (i:=0)) _
     · exact kL (kz (X:=K) (i:=0)) _
     · exact(kL (show K.σ (0:Fin 2)≫K.δ (2:Fin 3)=K.δ (1:Fin 2)≫K.σ (0:Fin 1) from kk (K.map_comp _ _) ((mR (fun f:⦋1⦌⟶⦋1⦌=>K.map f.op) (kb (fun x=>by fin_cases x<;>rfl))).trans (K.map_comp _ _))) _).trans (mR (K.σ 0) (ga b))
    have e:∀j:Fin 3,K.δ j (K.σ 1 u.1)=if j=0 then K.σ 0 b else u.1:=fun j=>by
     fin_cases j
     · exact(kL (show K.σ (1:Fin 2)≫K.δ (0:Fin 3)=K.δ (0:Fin 2)≫K.σ (0:Fin 1) from kk (K.map_comp _ _) ((mR (fun f:⦋1⦌⟶⦋1⦌=>K.map f.op) (kb (fun x=>by fin_cases x<;>rfl))).trans (K.map_comp _ _))) u.1).trans (mR (K.σ 0) u.2.2)
     · exact kL (ky (X:=K) (i:=1)) u.1
     · exact kL (kz (X:=K) (i:=(1:Fin 2))) u.1
    obtain⟨a,d⟩:=dL 1 (fun j _=>if j=0 then K.σ 0 (K.σ 0 b) else if j=2 then K.σ 1 u.1 else τ) (fun i j g h k=>by
     fin_cases i<;>fin_cases j<;>simp at g h k ⊢
     exacts[(e 0).trans (c 1).symm,h0.trans (c 2).symm,h2.trans (e 2).symm])
    exact⟨K.δ 1 a,kk (kL (kO (X:=K) (i:=(1:Fin 3)) (j:=(2:Fin 3)) (my 1)) a) ((mR (K.δ 1) (d 3 (by omega))).trans h1),(kL (kO (X:=K)
     (i:=0) (j:=0) (mU 0)) a).trans ((mR (K.δ 0) (d 0 (by omega))).trans (c 0)),kk (kL (kO (X:=K)
      (i:=1) (j:=1) (mU 1)) a) ((mR (K.δ 1) (d 2 (by omega))).trans (e 1))⟩
   trans:=fun{u v w} ⟨τ₁,a2,a0,a1⟩ ⟨τ₂,b2,b0,b1⟩=>by
    have c:∀j:Fin 3,K.δ j (K.σ 0 (K.σ 0 b))=K.σ 0 b:=fun j=>by
     fin_cases j
     · exact kL (ky (X:=K) (i:=0)) _
     · exact kL (kz (X:=K) (i:=0)) _
     · exact(kL (show K.σ (0:Fin 2)≫K.δ (2:Fin 3)=K.δ (1:Fin 2)≫K.σ (0:Fin 1) from kk (K.map_comp _ _) ((mR (fun f:⦋1⦌⟶⦋1⦌=>K.map f.op) (kb (fun x=>by fin_cases x<;>rfl))).trans (K.map_comp _ _))) _).trans (mR (K.σ 0) (ga b))
    obtain⟨a,d⟩:=dL 2 (fun j _=>if j=0 then K.σ 0 (K.σ 0 b) else if j=1 then τ₂ else τ₁) (fun i j g h k=>by
     fin_cases i<;>fin_cases j<;>simp at g h k ⊢
     exacts[b0.trans (c 0).symm,a0.trans (c 2).symm,a1.trans b2.symm])
    exact⟨K.δ 2 a,kk (kL (kO (X:=K)
     (i:=2) (j:=2) (mU 2)) a) ((mR (K.δ 2) (d 3 (by omega))).trans a2),(kL (kO (X:=K)
      (i:=0) (j:=1) (mx 1)) a).trans ((mR (K.δ 1) (d 0 (by omega))).trans (c 1)),(kL (kO (X:=K)
      (i:=1) (j:=1) (mU 1)) a).trans ((mR (K.δ 1) (d 1 (by omega))).trans b1)⟩}
def dT(K:mP)[K.KanComplex](b:K _⦋0⦌):Type:=Quotient (aL K b)
def gF{K:mP}{b:K _⦋0⦌}(u v w:dB K b):Prop:=∃τ:K _⦋2⦌,K.δ 2 τ=u.1∧K.δ 0 τ=v.1∧K.δ 1 τ=w.1
lemma bv{K:mP}[K.KanComplex]{b:K _⦋0⦌}(u v:dB K b):∃w:dB K b,gF u v w:=by
 obtain⟨c,a⟩:=jo 1 (fun j _=>if j=0 then v.1 else u.1) (fun i j d e f=>by
  fin_cases i<;>fin_cases j<;>simp at d e f ⊢
  exact u.2.2.trans v.2.1.symm)
 refine⟨⟨K.δ 1 c,?_,?_⟩,c,a 2 (by omega),a 0 (by omega),rfl⟩
 · exact kk (kL (kO (X:=K) (i:=1) (j:=1) (mU 1)) c) ((mR (K.δ 1) (a 2 (by omega))).trans u.2.1)
 · exact(kL (kO (X:=K)
   (i:=0) (j:=0) (mU 0)) c).trans ((mR (K.δ 0) (a 0 (by omega))).trans v.2.2)
lemma gV{K:mP}{n:ℕ}(i:Fin (n+2))(j:Fin (n+3))(b:Fin (n+2))(a:Fin (n+1))(h:lF j≫lG i=lG a≫lF b)(x:K _⦋n+1⦌):K.δ j (K.σ i x)=K.σ a (K.δ b x):=kk (kL (K.map_comp _ _) x)
  ((mR (fun g=>K.map g.op x) h).trans (kL (K.map_comp _ _) x))
lemma cI{K:mP}[K.KanComplex]{b:K _⦋0⦌}{o a t c wG vB:dB K b}(hu:bJ o a)(hv:bJ t c)(h1:gF o t wG)(h2:gF a c vB):bJ wG vB:=by
 obtain⟨J,P,N,O⟩:=h1;obtain⟨L,S,Q,R⟩:=h2;have v:gF o c wG∨True:=mY trivial;clear v;obtain⟨I,G,E,F⟩:=hv;obtain⟨k,p⟩:=dL 2 (fun j _=>if j=0 then I else if j=1 then K.σ 1 wG.1 else J) (fun i j d g h=>by
  fin_cases i<;>fin_cases j<;>simp at d g h ⊢
  · exact(gV 1 0 0 0 (kb (fun x=>by fin_cases x<;>rfl)) wG.1).trans ((mR (K.σ 0) wG.2.2).trans E.symm)
  · exact N.trans G.symm
  · exact O.trans (ft 1 2 (kb (fun x=>by fin_cases x<;>rfl)) wG.1).symm)
 have z:gF o c wG:=⟨K.δ 2 k,kk (kL (kO (X:=K) (i:=2) (j:=2) (mU 2)) k) ((mR (K.δ 2) (p 3 (by omega))).trans P),(kL (kO (X:=K)
  (i:=0) (j:=1) (mx 1)) k).trans ((mR (K.δ 1) (p 0 (by omega))).trans F),(kL (kO (X:=K)
   (i:=1) (j:=1) (mU 1)) k).trans ((mR (K.δ 1) (p 1 (by omega))).trans (kL (ky (X:=K) (i:=1)) wG.1))⟩
 obtain⟨w,V,T,U⟩:=z;obtain⟨H,D,B,C⟩:=hu;obtain⟨τv,e⟩:=jo 0 (fun j _=>if j=1 then c.1 else K.σ 0 b) (fun i j d g h=>by
  fin_cases i<;>fin_cases j<;>simp at d g h ⊢
  exact(ga b).trans c.2.1.symm)
 obtain⟨l,q⟩:=dL 1 (fun j _=>if j=0 then τv else if j=2 then w else H) (fun i j d g h=>by
  fin_cases i<;>fin_cases j<;>simp at d g h ⊢
  · exact T.trans (e 1 (by omega)).symm
  · exact B.trans (e 2 (by omega)).symm
  · exact D.trans V.symm)
 have A:gF a (⟨K.δ 0 τv,kk (kL (kO (X:=K) (i:=0) (j:=1) (mx 1)) τv) ((mR (K.δ 0) (e 2 (by omega))).trans (gM b)),kk (kL (kO (X:=K)
  (i:=0) (j:=0) (mU 0)) τv)
  ((mR (K.δ 0) (e 1 (by omega))).trans c.2.2)⟩) wG:=⟨K.δ 1 l,kk (kL (kO (X:=K) (i:=(1:Fin 3)) (j:=(2:Fin 3)) (my 1)) l) ((mR (K.δ 1) (q 3 (by omega))).trans C),(kL (kO (X:=K)
   (i:=0) (j:=0) (mU 0)) l).trans ((mR (K.δ 0) (q 0 (by omega))).trans rfl),kk (kL (kO (X:=K)
    (i:=1) (j:=1) (mU 1)) l) ((mR (K.δ 1) (q 2 (by omega))).trans U)⟩
 obtain⟨y,Y,d0,W⟩:=A;have ai:K.δ 0 τv=K.δ 0 τv:=rfl
 obtain⟨m,r⟩:=dL 1 (fun j _=>if j=0 then τv else if j=2 then L else K.σ 1 a.1) (fun i j d g h=>by
  fin_cases i<;>fin_cases j<;>simp at d g h ⊢
  · exact Q.trans (e 1 (by omega)).symm
  · exact(gV 1 0 0 0 (kb (fun x=>by fin_cases x<;>rfl)) a.1).trans ((mR (K.σ 0) a.2.2).trans (e 2 (by omega)).symm)
  · exact(ft 1 2 (kb (fun x=>by fin_cases x<;>rfl)) a.1).trans S.symm)
 have u:gF a ⟨K.δ 0 τv,kk (kL (kO (X:=K) (i:=0) (j:=1) (mx 1)) τv) ((mR (K.δ 0) (e 2 (by omega))).trans (gM b)),kk (kL (kO (X:=K)
  (i:=0) (j:=0) (mU 0)) τv)
  ((mR (K.δ 0) (e 1 (by omega))).trans c.2.2)⟩ vB:=⟨K.δ 1 m,kk (kL (kO (X:=K) (i:=(1:Fin 3)) (j:=(2:Fin 3)) (my 1)) m) ((mR (K.δ 1) (r 3 (by omega))).trans (kL (ky (X:=K) (i:=1)) a.1)),(kL (kO (X:=K)
   (i:=0) (j:=0) (mU 0)) m).trans ((mR (K.δ 0) (r 0 (by omega))).trans rfl),kk (kL (kO (X:=K)
    (i:=1) (j:=1) (mU 1)) m)
    ((mR (K.δ 1) (r 2 (by omega))).trans R)⟩
 obtain⟨M,e2,Z,e1⟩:=u;obtain⟨n,s⟩:=dL 1 (fun j _=>if j=0 then K.σ 1 (K.δ 0 τv) else if j=2 then M else y) (fun i j d g h=>by
  fin_cases i<;>fin_cases j<;>simp at d g h ⊢
  · exact Z.trans (kL (ky (X:=K) (i:=1)) _).symm
  · exact d0.trans (kL (kz (X:=K) (i:=(1:Fin 2))) _).symm
  · exact Y.trans e2.symm)
 exact⟨K.δ 1 n,kk (kL (kO (X:=K) (i:=(1:Fin 3)) (j:=(2:Fin 3)) (my 1)) n)
  ((mR (K.δ 1) (s 3 (by omega))).trans W),(kL (kO (X:=K)
   (i:=0) (j:=0) (mU 0)) n).trans ((mR (K.δ 0) (s 0 (by omega))).trans ((kL (show K.σ (1:Fin 2)≫K.δ (0:Fin 3)=K.δ (0:Fin 2)≫K.σ (0:Fin 1) from kk (K.map_comp _ _) ((mR (fun f:⦋1⦌⟶⦋1⦌=>K.map f.op) (kb (fun x=>by fin_cases x<;>rfl))).trans (K.map_comp _ _))) _).trans (mR (K.σ 0)
    (kk (kL (kO (X:=K)
     (i:=0) (j:=0) (mU 0)) τv)
     ((mR (K.δ 0) (e 1 (by omega))).trans c.2.2))))),kk (kL (kO (X:=K)
   (i:=1) (j:=1) (mU 1)) n)
   ((mR (K.δ 1) (s 2 (by omega))).trans e1)⟩
lemma fG{K:mP}[K.KanComplex]{b:K _⦋0⦌}(u:dB K b):∃v:dB K b,gF v u ⟨K.σ 0 b,ga b,gM b⟩:=by
 obtain⟨c,a⟩:=jo 2 (fun j _=>if j=0 then u.1 else K.σ 0 b) (fun i j d e f=>by
  fin_cases i<;>fin_cases j<;>simp at d e f ⊢ ;exact(gM b).trans u.2.2.symm)
 exact⟨⟨K.δ 2 c,(kL (kO (X:=K)
  (i:=1) (j:=1) (mU 1)) c).trans ((mR (K.δ 1) (a 1 (by omega))).trans (ga b)),(kL (kO (X:=K)
   (i:=0) (j:=1) (mx 1)) c).trans ((mR (K.δ 1) (a 0 (by omega))).trans u.2.1)⟩,c,rfl,a 0 (by omega),a 1 (by omega)⟩
instance(K:mP)[K.KanComplex] (b:K _⦋0⦌):
 Group (dT K b) where
 one:=zC (aL K b) ⟨K.σ 0 b,ga b,gM b⟩
 mul:=lift₂ (s₁:=aL K b) (s₂:=aL K b)
  (fun u v=>zC (aL K b) (bv u v).choose)
  fun _ _ _ _ p Y=>sound (cI (show bJ _ _ from p) (show bJ _ _ from Y)
   (bv _ _).choose_spec (bv _ _).choose_spec)
 inv:=Quotient.lift (s:=aL K b)
  (fun u=>zC (aL K b) (fG u).choose)
  fun h H p=>sound (by
   obtain⟨L,P,N,O⟩:=(fG h).choose_spec;obtain⟨M,S,Q,R⟩:=(fG H).choose_spec;obtain⟨η,V,T,U⟩:=p;obtain⟨n,o⟩:=dL 3 (fun j _=>if j=0 then η else if j=1 then K.σ 0 (K.σ 0 b) else M) (fun i j k l m=>by
    fin_cases i<;>fin_cases j<;>simp at k l m ⊢
    · exact(kL (ky (X:=K) (i:=0)) _).trans T.symm
    · exact Q.trans U.symm
    · exact R.trans (kL (kz (X:=K) (i:=0)) _).symm)
   obtain⟨e,g⟩:=dL 3 (fun j _=>if j=0 then K.σ 0 h.1 else if j=1 then K.δ 3 n else L) (fun i j k l m=>by
    fin_cases i<;>fin_cases j<;>simp at k l m ⊢
    · exact((kL (kO (X:=K) (i:=0) (j:=2) (mx 2)) n).trans ((mR (K.δ 2) (o 0 (by omega))).trans V)).trans (kL (ky (X:=K) (i:=0)) h.1).symm
    · exact N.trans (ft 0 1 (kb (fun x=>by fin_cases x<;>rfl)) h.1).symm
    · exact O.trans ((kL (kO (X:=K) (i:=(1:Fin 3)) (j:=(2:Fin 3)) (my 1)) n).trans ((mR (K.δ 2) (o 1 (by omega))).trans ((kL (show K.σ (0:Fin 2)≫K.δ (2:Fin 3)=K.δ (1:Fin 2)≫K.σ (0:Fin 1) from kk (K.map_comp _ _) ((mR (fun f:⦋1⦌⟶⦋1⦌=>K.map f.op) (kb (fun x=>by fin_cases x<;>rfl))).trans (K.map_comp _ _))) _).trans (mR (K.σ 0) (ga b))))).symm)
   exact⟨K.δ 3 e,(kL (kO (X:=K)
    (i:=2) (j:=2) (mU 2)) e).trans ((mR (K.δ 2) (g 2 (by omega))).trans P),(kL (kO (X:=K)
     (i:=0) (j:=2) (mx 2)) e).trans ((mR (K.δ 2) (g 0 (by omega))).trans ((kL (show K.σ (0:Fin 2)≫K.δ (2:Fin 3)=K.δ (1:Fin 2)≫K.σ (0:Fin 1) from kk (K.map_comp _ _) ((mR (fun f:⦋1⦌⟶⦋1⦌=>K.map f.op) (kb (fun x=>by fin_cases x<;>rfl))).trans (K.map_comp _ _))) h.1).trans (mR (K.σ 0) h.2.1))),(kL (kO (X:=K) (i:=(1:Fin 3)) (j:=(2:Fin 3)) (my 1)) e).trans ((mR (K.δ 2) (g 1 (by
     omega))).trans ((kL (kO (X:=K)
     (i:=2) (j:=2) (mU 2)) n).trans ((mR (K.δ 2) (o 2 (by omega))).trans S)))⟩)
 mul_assoc a c d:=by
  refine Quotient.inductionOn₃ a c d fun u v w=>sound ?_
  obtain⟨Z,q,z,t,y⟩:=bv u v;obtain⟨vw,r,C,A,B⟩:=bv v w;obtain⟨uvw,D,G,E,F⟩:=bv Z w;obtain⟨e,g⟩:=dL 2 (fun j _=>if j=0 then r else if j=1 then D else q) (fun i j k l m=>by
   fin_cases i<;>fin_cases j<;>simp at k l m ⊢
   · exact E.trans A.symm
   · exact t.trans C.symm
   · exact y.trans G.symm)
  have W:gF u vw uvw:=⟨K.δ 2 e,kk (kL (kO (X:=K) (i:=2) (j:=2) (mU 2)) e) ((mR (K.δ 2) (g 3 (by omega))).trans z),(kL (kO (X:=K)
   (i:=0) (j:=1) (mx 1)) e).trans ((mR (K.δ 1) (g 0 (by omega))).trans B),(kL (kO (X:=K)
    (i:=1) (j:=1) (mU 1)) e).trans ((mR (K.δ 1) (g 1 (by omega))).trans F)⟩
  have I:=cI (show bJ _ _ from (aL K b).iseqv.refl u) (show bJ _ _ from (aL K b).iseqv.refl v) (bv u v).choose_spec ⟨q,z,t,y⟩;have J:=cI (show bJ _ _ from (aL K b).iseqv.refl v) (show bJ _ _ from (aL K b).iseqv.refl w) ⟨r,C,A,B⟩ (bv v w).choose_spec;exact(aL K b).iseqv.trans (cI I (show bJ _ _ from (aL K b).iseqv.refl w) (bv _ w).choose_spec ⟨D,G,E,F⟩) (cI (show bJ _ _ from (aL K b).iseqv.refl u) J W (bv u _).choose_spec)
 one_mul a:=inductionOn a fun u=>sound
  (cI (show bJ _ _ from (aL K b).iseqv.refl _) (show bJ _ _ from (aL K b).iseqv.refl u)
   (bv _ u).choose_spec ⟨K.σ 0 u.1,(gV 0 2 1 0 (kb (fun x=>by fin_cases x<;>rfl)) u.1).trans (mR (K.σ 0) u.2.1),kL (ky (X:=K) (i:=0)) u.1,kL (kz (X:=K) (i:=0)) u.1⟩)
 mul_one a:=inductionOn a fun u=>sound
  (cI (show bJ _ _ from (aL K b).iseqv.refl u) (show bJ _ _ from (aL K b).iseqv.refl _)
   (bv u _).choose_spec ⟨K.σ 1 u.1,kL (kz (X:=K) (i:=(1:Fin 2))) u.1,(kL (show K.σ (1:Fin 2)≫K.δ (0:Fin 3)=K.δ (0:Fin 2)≫K.σ (0:Fin 1) from kk (K.map_comp _ _) ((mR (fun f:⦋1⦌⟶⦋1⦌=>K.map f.op) (kb (fun x=>by fin_cases x<;>rfl))).trans (K.map_comp _ _))) u.1).trans (mR (K.σ 0) u.2.2),kL (ky (X:=K) (i:=1)) u.1⟩)
 inv_mul_cancel a:=inductionOn a fun u=>sound
  (cI (show bJ _ _ from (aL K b).iseqv.refl _) (show bJ _ _ from (aL K b).iseqv.refl u)
   (bv _ u).choose_spec (fG u).choose_spec)
lemma e5{K:mP}[K.KanComplex]{b:K _⦋0⦌}{u v w:dB K b}(h:gF u v w):(show dT K b from zC (aL K b) u)*(show dT K b from zC (aL K b) v)=(show dT K b from zC (aL K b) w):=sound (cI (show bJ _ _ from (aL K b).iseqv.refl u)
  (show bJ _ _ from (aL K b).iseqv.refl v) (bv u v).choose_spec h)
structure aA(K:mP) (b:K _⦋0⦌) (m:ℕ) where
 val:K _⦋m+1⦌
 v0:K.map (k7 ⦋0⦌ ⦋m+1⦌ 0).op val=b
 d0:K.δ 0 val=K.map (k7 ⦋m⦌ ⦋0⦌ 0).op b
lemma bA{K:mP}{b:K _⦋0⦌}{m:ℕ}{x y:aA K b m}(h:x.val=y.val):x=y:=by
 cases x;cases y;cases h;rfl
def aM(K:mP)(b:K _⦋0⦌):mP where
 obj n:=aA K b n.unop.len
 map θ:=ml fun s=>⟨K.map (mt θ.unop).op s.val,(kL (K.map_comp _ _).symm s.val).trans s.v0,(kL (K.map_comp _ _).symm s.val).trans ((mR (fun f:_⟶_=>K.map f.op s.val)
  (show lF 0≫mt θ.unop=θ.unop≫lF 0 from rfl)).trans ((kL (K.map_comp _ _) s.val).trans ((mR (K.map θ) s.d0).trans (kL (K.map_comp _ _).symm b))))⟩
 map_id n:=kQ _ _ fun s=>bA
  ((mR (fun f:⦋n.unop.len+1⦌⟶⦋n.unop.len+1⦌=>K.map f.op s.val)
   (show mt (𝟙 n.unop)=𝟙 ⦋n.unop.len+1⦌ from kb (Fin.cases rfl fun _=>rfl))).trans (kL (K.map_id (op ⦋n.unop.len+1⦌)) s.val))
 map_comp θ₁ θ₂:=kQ _ _ fun s=>bA
  ((mR (fun f:_⟶_=>K.map f.op s.val)
   (show mt (θ₂.unop≫θ₁.unop)=mt θ₂.unop≫mt θ₁.unop from kb (Fin.cases rfl fun _=>rfl))).trans (kL (K.map_comp (mt θ₁.unop).op (mt θ₂.unop).op) s.val))
def aP(K:mP)(b:K _⦋0⦌):(aM K b) _⦋0⦌:=(⟨K.σ 0 b,(kL (K.map_comp _ _).symm b).trans ((mR (fun f:⦋0⦌⟶⦋0⦌=>K.map f.op b) (lL _ _)).trans (kL (K.map_id _) b)),(gM b).trans ((mR (fun f:⦋0⦌⟶⦋0⦌=>K.map f.op b)
 (lL _ _)).trans (kL (K.map_id _) b)).symm⟩:
 aA K b 0)
def iG(K:mP)(b:K _⦋0⦌):aM K b≅y3 (mg K b) (mF b:Δ[0]⟶K) where
 hom:=pullback.lift
  {app:=fun _=>ml fun s=>⟨aA.val s,aA.v0 s⟩,naturality:=fun _ _ _=>rfl}
  (lp _)
  (kc (fun _ s=>aA.d0 s))
 inv:=
  {app:=fun n=>ml fun z=>let u:=(mo (mg K b) (mF b:Δ[0]⟶K)).app n z
    (⟨u.1,u.2,(kd (z5 (f:=mg K b) (g:=(mF b:Δ[0]⟶K))) n) z⟩:
     aA K b n.unop.len)
   naturality:=fun _ _ a=>kQ _ _ fun z=>bA
    (mR z6 (kL
     ((mo (mg K b) (mF b:Δ[0]⟶K)).naturality a) z))}
 hom_inv_id:=kc (fun n s=>bA
  (mR z6 ((kd (lJ (f:=mg K b) (g:=(mF b:Δ[0]⟶K)) _ _ _) n) s)))
 inv_hom_id:=pullback.hom_ext
  (by rw[z1,lJ];rfl)
  (kX _ _)
instance(K:mP)[K.KanComplex] (b:K _⦋0⦌):
 (aM K b).KanComplex:=by
 have:Fibration (mg K b):=gD K b;have:(Δ[0]:mP).KanComplex:=eV;have:(y3 (mg K b) (mF b:Δ[0]⟶K)).KanComplex:=it (mg K b) (mF b:Δ[0]⟶K);have:Fibration (iG K b).hom:=e9 (iG K b).hom;exact cO (iG K b).hom
lemma h8{K:mP} [K.KanComplex] (k:Fin 5) (f:Fin 5->K _⦋3⦌) (e:∀(i j:Fin 5)(a:i<j),i≠k->j≠k->K.δ ⟨i.1,by have:i.1<j.1:=a;omega⟩ (f j)=K.δ ⟨j.1-1,by have:i.1<j.1:=a;omega⟩ (f i)):
 ∃c:K _⦋4⦌,∀(j:Fin 5),j≠k->K.δ j c=f j:=by
 let g:∀j:Fin 5,j≠k->(Δ[3]⟶K):=fun j _=>k6 (f j)
 have h:lD g:=fun i j l b a=>kK (by
  rw[bO,bO,k4,k4];exact(e i j a l b).symm)
 obtain⟨c,d⟩:=h.exists_lift_of_kanComplex;exact⟨lR c,fun j b=>by
  have:=mR lR (d j b);rwa[bO,k4] at this⟩
lemma dF{K:mP}{b:K _⦋0⦌}(u:dB (aM K b) (aP K b)):let b2:=K.σ 0 (K.σ 0 b)
 (∀j:Fin 3,K.δ j (aA.val u.1)=K.σ 0 b)∧(∀j:Fin 4,K.δ j (K.σ 0 (aA.val u.1))=if j=0∨j=1 then (aA.val u.1) else b2)∧(∀j:Fin 4,K.δ j (K.σ 1 (aA.val u.1))=if j=1∨j=2 then (aA.val u.1) else b2)∧(∀j:Fin 4,K.δ j (K.σ 2 (aA.val u.1))=if j=2∨j=3 then (aA.val u.1) else b2):=by
 have d:K.map (k7 ⦋1⦌ ⦋0⦌ 0).op b=K.σ 0 b:=mR (fun g:⦋1⦌⟶⦋0⦌=>K.map g.op b) (lL _ _);have c:K.σ 1 (K.σ 0 b)=K.σ 0 (K.σ 0 b):=kk (kL (K.map_comp _ _) b) ((mR (fun g:⦋2⦌⟶⦋0⦌=>K.map g.op b) (lL _ _)).trans (kL (K.map_comp _ _) b));have a:∀j:Fin 3,K.δ j (aA.val u.1)=K.σ 0 b:=fun j=>by
  fin_cases j
  · exact(aA.d0 u.1).trans d
  · exact((mR (fun g:⦋1⦌⟶⦋2⦌=>K.map g.op u.1.val) (kb (fun x=>by fin_cases x<;>rfl))).trans (mR aA.val u.2.2)).trans (mR (fun g:⦋1⦌⟶⦋0⦌=>K.map g.op b) (lL _ _))
  · exact((mR (fun g:⦋1⦌⟶⦋2⦌=>K.map g.op u.1.val) (kb (fun x=>by fin_cases x<;>rfl))).trans (mR aA.val u.2.1)).trans (mR (fun g:⦋1⦌⟶⦋0⦌=>K.map g.op b) (lL _ _))
 refine⟨a,fun j=>?_,fun j=>?_,fun j=>?_⟩
 · fin_cases j
   · exact ft 0 0 (kb (fun x=>by fin_cases x<;>rfl)) u.1.val
   · exact ft 0 1 (kb (fun x=>by fin_cases x<;>rfl)) u.1.val
   · exact(gV 0 2 1 0 (kb (fun x=>by fin_cases x<;>rfl)) u.1.val).trans (mR (K.σ 0) (a 1))
   · exact(gV 0 3 2 0 (kb (fun x=>by fin_cases x<;>rfl)) u.1.val).trans (mR (K.σ 0) (a 2))
 · fin_cases j
   · exact(gV 1 0 0 0 (kb (fun x=>by fin_cases x<;>rfl)) u.1.val).trans (mR (K.σ 0) (a 0))
   · exact ft 1 1 (kb (fun x=>by fin_cases x<;>rfl)) u.1.val
   · exact ft 1 2 (kb (fun x=>by fin_cases x<;>rfl)) u.1.val
   · exact(gV 1 3 2 1 (kb (fun x=>by fin_cases x<;>rfl)) u.1.val).trans ((mR (K.σ 1) (a 2)).trans c)
 · fin_cases j
   · exact(gV 2 0 0 1 (kb (fun x=>by fin_cases x<;>rfl)) u.1.val).trans ((mR (K.σ 1) (a 0)).trans c)
   · exact(gV 2 1 1 1 (kb (fun x=>by fin_cases x<;>rfl)) u.1.val).trans ((mR (K.σ 1) (a 1)).trans c)
   · exact ft 2 2 (kb (fun x=>by fin_cases x<;>rfl)) u.1.val
   · exact ft 2 3 (kb (fun x=>by fin_cases x<;>rfl)) u.1.val
lemma hh{K:mP}[K.KanComplex]{b:K _⦋0⦌}(u:dB (aM K b) (aP K b)):∃t:K _⦋3⦌,∀r:Fin 4,K.δ r t=if r=0∨r=3 then (aA.val u.1) else K.σ 0 (K.σ 0 b):=by
 obtain⟨_,e,d,f⟩:=dF u;obtain⟨a,c⟩:=h8 2 ![K.σ 1 (aA.val u.1),K.σ 2 (aA.val u.1),K.σ 0 (aA.val u.1),K.σ 0 (aA.val u.1),K.σ 1 (aA.val u.1)] (fun i j g h k=>by fin_cases i<;>fin_cases j<;>simp at g h k ⊢<;>simp[e,d,f]);refine⟨K.δ 2 a,fun r=>?_⟩
 fin_cases r
 · exact(kL (kO (X:=K) (i:=0) (j:=1) (mx 1)) a).trans ((mR (K.δ 1) (c 0 (by omega))).trans (kL (ky (X:=K) (i:=1)) _))
 · exact(kL (kO (X:=K) (i:=1) (j:=1) (mU 1)) a).trans ((mR (K.δ 1) (c 1 (by omega))).trans (f 1))
 · exact kk (kL (kO (X:=K) (i:=2) (j:=2) (mU 2)) a) ((mR (K.δ 2) (c 3 (by omega))).trans (e 2))
 · exact kk (kL (kO (X:=K) (i:=(2:Fin 4)) (j:=(3:Fin 4)) (my 2)) a) ((mR (K.δ 2) (c 4 (by omega))).trans (kL (kz (X:=K) (i:=1)) _))
lemma hC{K:mP}[K.KanComplex]{b:K _⦋0⦌}(v u:dB (aM K b) (aP K b)):∃t:K _⦋3⦌,∀r:Fin 4,K.δ r t=if r=0∨r=1 then (aA.val v.1) else (aA.val u.1):=by
 obtain⟨_,e,_,_⟩:=dF v;obtain⟨_,_,_,d⟩:=dF u;obtain⟨a,c⟩:=h8 2 ![K.σ 0 (aA.val v.1),K.σ 0 (aA.val v.1),K.σ 0 (aA.val v.1),K.σ 2 (aA.val u.1),K.σ 2 (aA.val u.1)] (fun i j f g h=>by fin_cases i<;>fin_cases j<;>simp at f g h ⊢<;>simp[e,d]);refine⟨K.δ 2 a,fun r=>?_⟩
 fin_cases r
 · exact(kL (kO (X:=K) (i:=0) (j:=1) (mx 1)) a).trans ((mR (K.δ 1) (c 0 (by omega))).trans (e 1))
 · exact(kL (kO (X:=K) (i:=1) (j:=1) (mU 1)) a).trans ((mR (K.δ 1) (c 1 (by omega))).trans (e 1))
 · exact kk (kL (kO (X:=K) (i:=2) (j:=2) (mU 2)) a) ((mR (K.δ 2) (c 3 (by omega))).trans (d 2))
 · exact kk (kL (kO (X:=K) (i:=(2:Fin 4)) (j:=(3:Fin 4)) (my 2)) a) ((mR (K.δ 2) (c 4 (by omega))).trans (d 2))
lemma ef{K:mP}[K.KanComplex]{b:K _⦋0⦌}{u v w:dB (aM K b) (aP K b)}(h:(show dT (aM K b) (aP K b) from zC (aL _ _) u)*(show dT (aM K b) (aP K b) from zC (aL _ _) v)=(show dT (aM K b) (aP K b) from zC (aL _ _) w)):∃ω:K _⦋3⦌,∀r:Fin 4,K.δ r ω=if r=0 then K.σ 0 (K.σ 0 b) else if r=1 then (aA.val v.1) else if r=2 then (aA.val w.1) else (aA.val u.1):=by
 have n:K.map (k7 ⦋2⦌ ⦋0⦌ 0).op b=K.σ 0 (K.σ 0 b):=(mR (fun f:⦋2⦌⟶⦋0⦌=>K.map f.op b) (lL _ _)).trans (kL (K.map_comp (lG (0:Fin 1)).op (lG (0:Fin 2)).op) b);obtain⟨B,m,l,e,k⟩:=bv u v;have o:bJ B w:=Quotient.exact ((e5 ⟨m,l,e,k⟩).symm.trans h);obtain⟨C,y,s,t⟩:=o;obtain⟨a,d⟩:=dL 2 (fun j _=>if j=0 then (aM K b).σ 1 v.1 else if j=1 then C else m) (fun i j p z A=>by
  fin_cases i<;>fin_cases j<;>simp at p z A ⊢
  · exact s.trans ((kL (show(aM K b).σ (1:Fin 2)≫(aM K b).δ (0:Fin 3)=(aM K b).δ (0:Fin 2)≫(aM K b).σ (0:Fin 1) from kk ((aM K b).map_comp _ _) ((mR (fun f:⦋1⦌⟶⦋1⦌=>(aM K b).map f.op) (kb (fun x=>by fin_cases x<;>rfl))).trans ((aM K b).map_comp _ _))) v.1).trans (mR ((aM K b).σ 0) v.2.2)).symm
  · exact e.trans (ft (K:=aM K b) 1 2 (kb (fun x=>by fin_cases x<;>rfl)) v.1).symm
  · exact k.trans y.symm)
 let σ:aA K b 2:=(aM K b).δ 2 a;refine⟨σ.val,fun r=>?_⟩
 have c:∀q:Fin 3,K.δ q.succ σ.val=((aM K b).δ q σ).val:=fun q=>mR (fun g:⦋2⦌⟶⦋3⦌=>K.map g.op σ.val) (kb (fun x=>by fin_cases q<;>fin_cases x<;>rfl))
 fin_cases r<;>dsimp only
 · exact σ.d0.trans n
 · exact(c 0).trans (mR aA.val ((kL (kO
   (X:=aM K b) (i:=0) (j:=1) (mx 1)) a).trans ((mR ((aM K b).δ 1) (d 0 (by omega))).trans (kL (ky (X:=aM K b) (i:=1)) v.1))))
 · exact(c 1).trans (mR aA.val ((kL (kO
   (X:=aM K b) (i:=1) (j:=1) (mU 1)) a).trans ((mR ((aM K b).δ 1) (d 1 (by omega))).trans t)))
 · exact(c 2).trans (mR aA.val (kk (kL (kO
   (X:=aM K b) (i:=2) (j:=2) (mU 2)) a)
   ((mR ((aM K b).δ 2) (d 3 (by omega))).trans l)))
instance fx (K:mP)[K.KanComplex] (b:K _⦋0⦌):CommGroup (dT (aM K b) (aP K b)) where
 mul_comm x y:=by
  have E:K.map (k7 ⦋2⦌ ⦋0⦌ 0).op b=K.σ 0 (K.σ 0 b):=(mR (fun f:⦋2⦌⟶⦋0⦌=>K.map f.op b) (lL _ _)).trans (kL (K.map_comp (lG (0:Fin 1)).op (lG (0:Fin 2)).op) b);refine Quotient.inductionOn₂ x y fun u v=>?_
  obtain⟨w,L,J,H,I⟩:=bv u v;have t:=e5 ⟨L,J,H,I⟩;obtain⟨o,z⟩:=ef t;obtain⟨_,M,A,_⟩:=dF u;obtain⟨_,_,_,B⟩:=dF v;obtain⟨_,C,D,_⟩:=dF w;obtain⟨F,p⟩:=hh u;obtain⟨G,s⟩:=hC v u;obtain⟨c,h⟩:=h8 2 ![K.σ 1 (aA.val w.1),o,o,K.σ 0 (aA.val w.1),K.σ 1 (aA.val u.1)] (fun i j l m n=>by
   fin_cases i<;>fin_cases j<;>simp at l m n ⊢ <;>
   simp[C,D,A,z])
  have q:∀r:Fin 4,K.δ r (K.δ 2 c)=if r=0 then (aA.val w.1) else if r=1 then (aA.val v.1) else if r=2 then K.σ 0 (K.σ 0 b) else (aA.val u.1):=fun r=>by
   fin_cases r
   · exact(kL (kO (X:=K) (i:=0) (j:=1) (mx 1)) c).trans ((mR (K.δ 1) (h 0 (by omega))).trans (kL (ky (X:=K) (i:=1)) _))
   · exact(kL (kO (X:=K) (i:=1) (j:=1) (mU 1)) c).trans ((mR (K.δ 1) (h 1 (by omega))).trans (by simpa using z 1))
   · exact kk (kL (kO (X:=K) (i:=2) (j:=2) (mU 2)) c) ((mR (K.δ 2) (h 3 (by omega))).trans ((C 2).trans (zN (by decide))))
   · exact kk (kL (kO (X:=K) (i:=(2:Fin 4)) (j:=(3:Fin 4)) (my 2)) c) ((mR (K.δ 2) (h 4 (by omega))).trans ((A 2).trans (zM (mY rfl))))
  obtain⟨e,k⟩:=h8 0 ![o,K.σ 2 (aA.val v.1),F,K.δ 2 c,G] (fun i j l m n=>by
   fin_cases i<;>fin_cases j<;>simp at l m n ⊢ <;>
   simp[B,p,q,s])
  let a:=K.δ 0 e;have d:∀r:Fin 4,K.δ r a=if r=0 then K.σ 0 (K.σ 0 b) else if r=1 then (aA.val u.1) else if r=2 then (aA.val w.1) else (aA.val v.1):=fun r=>by
   fin_cases r
   · exact kk (kL (kO (X:=K) (i:=0) (j:=0) (mU 0)) e) ((mR (K.δ 0) (k 1 (by omega))).trans ((B 0).trans (zN (by decide))))
   · exact kk (kL (kO (X:=K) (i:=0) (j:=1) (mx 1)) e) ((mR (K.δ 0) (k 2 (by omega))).trans ((p 0).trans (zM (mX rfl))))
   · exact kk (kL (kO (X:=K) (i:=0) (j:=2) (mx 2)) e) ((mR (K.δ 0) (k 3 (by omega))).trans ((q 0).trans (zM rfl)))
   · exact kk (kL (kO (X:=K) (i:=0) (j:=3) (mx 3)) e) ((mR (K.δ 0) (k 4 (by omega))).trans ((s 0).trans (zM (mX rfl))))
  exact t.trans (e5 ⟨(⟨a,by
   exact(mR (fun g:⦋0⦌⟶⦋3⦌=>K.map g.op a) (kb (fun i=>by
    fin_cases i;rfl))).trans ((kL (K.map_comp (lF (3:Fin 4)).op
    (k7 ⦋0⦌ ⦋2⦌ 0).op) a).trans ((mR (K.map (k7 ⦋0⦌ ⦋2⦌ 0).op) (d 3)).trans (aA.v0 v.1))),(d 0).trans E.symm⟩:aA K b 2),bA ((mR (fun g:⦋2⦌⟶⦋3⦌=>K.map g.op a)
    (kb (fun x=>by fin_cases x<;>rfl))).trans (show K.δ 3 a=v.1.val by simpa using d 3)),bA ((mR (fun g:⦋2⦌⟶⦋3⦌=>K.map g.op a)
    (kb (fun x=>by fin_cases x<;>rfl))).trans (show K.δ 1 a=u.1.val by simpa using d 1)),bA ((mR (fun g:⦋2⦌⟶⦋3⦌=>K.map g.op a)
    (kb (fun x=>by fin_cases x<;>rfl))).trans (show K.δ 2 a=w.1.val by simpa using d 2))⟩).symm
lemma hW{K:mP}[K.KanComplex]{b:K _⦋0⦌}{a c d s:dB (aM K b) (aP K b)}(h:(show dT (aM K b) (aP K b) from zC (aL _ _) a)*(show dT (aM K b) (aP K b) from zC (aL _ _) c)=(show dT (aM K b) (aP K b) from zC (aL _ _) s)*(show dT (aM K b) (aP K b) from zC (aL _ _) d)):∃T:K _⦋3⦌,K.δ 0 T=(aA.val c.1)∧K.δ 1 T=(aA.val d.1)∧K.δ 2 T=(aA.val a.1)∧K.δ 3 T=(aA.val s.1):=by
 obtain⟨p,A,z,x,y⟩:=bv a c;have o:=e5 ⟨A,z,x,y⟩;obtain⟨l,g⟩:=ef o;obtain⟨q,k⟩:=ef (kk h o);obtain⟨t,m⟩:=hh c;obtain⟨u,n⟩:=hC c d;obtain⟨e,f⟩:=h8 4 ![t,u,l,q,l] (fun i j r v w=>by
  fin_cases i<;>fin_cases j<;>simp at r v w ⊢ <;>
  simp[m,n,g,k])
 exact⟨K.δ 4 e,(kL (kO (X:=K)
  (i:=0) (j:=3) (mx 3)) e).trans ((mR (K.δ 3) (f 0 (by omega))).trans (by simp[m])),(kL (kO (X:=K) (i:=(1:Fin 4)) (j:=(3:Fin 4)) (my 1)) e).trans ((mR (K.δ 3) (f 1 (by omega))).trans (by simp[n])),(kL (kO (X:=K) (i:=(2:Fin 4)) (j:=(3:Fin 4)) (my 2)) e).trans ((mR (K.δ 3) (f 2 (by omega))).trans (by simp[g])),(kL (kO (X:=K)
   (i:=3) (j:=3) (mU 3)) e).trans ((mR (K.δ 3) (f 3 (by omega))).trans (by simp[k]))⟩
def di(a:Fin 3)(c:Fin 2):Fin 4:=if a=0 then 0 else if a=1 then 1 else if c=0 then 2 else 3
def de(a:Fin 3)(c:Fin 2):Fin 4:=if a=0 then 0 else if c=0 then 1 else if a=1 then 2 else 3
def cU(a:Fin 3)(c:Fin 2):Fin 4:=if c=0 then 0 else if a=0 then 1 else if a=1 then 2 else 3
lemma jL{a b:Fin 3}{c w5:Fin 2}(d:a≤b)(e:c≤w5):di a c≤di b w5:=by
 fin_cases a<;>fin_cases b<;>fin_cases c<;>fin_cases w5<;>simp[di] at d e ⊢
lemma jM{a b:Fin 3}{c w5:Fin 2}(f:a≤b)(g:c≤w5)(d:a=2->c=1)(e:b=2->w5=1):de a c≤de b w5:=by
 fin_cases a<;>fin_cases b<;>fin_cases c<;>fin_cases w5<;>simp[de] at f g d e ⊢
lemma jH{a b:Fin 3}{c w5:Fin 2}(f:a≤b)(g:c≤w5)(d:c=0->a=0)(e:w5=0->b=0):cU a c≤cU b w5:=by
 fin_cases a<;>fin_cases b<;>fin_cases c<;>fin_cases w5<;>simp[cU] at f g d e ⊢
lemma h7{a b c d:Fin 2}(e:a≤b)(hb:c≤d):(if a=0 then (0:Fin 3) else if c=0 then 1 else 2)≤(if b=0 then 0 else if d=0 then 1 else 2):=by
 fin_cases a<;>fin_cases b<;>fin_cases c<;>fin_cases d<;>simp at e hb ⊢
def du{L:mP}(A B:Fin 7->L _⦋2⦌){m:ℕ}(j:Fin 7)(a β:Fin (m+1) →o Fin 2):L _⦋m⦌:=if ∃i,a i=1∧β i=0 then L.map (zD (k3
   ⟨fun i=>if a i=0 then 0 else if β i=0 then 1 else 2,fun _ _ h=>h7 (a.monotone h) (β.monotone h)⟩:⦋m⦌⟶⦋2⦌)) (A j)
 else L.map (zD (k3
   ⟨fun i=>if β i=0 then 0 else if a i=0 then 1 else 2,fun _ _ h=>h7 (β.monotone h) (a.monotone h)⟩:⦋m⦌⟶⦋2⦌)) (B j)
def cE{L:mP}(T0 T1 T2:Fin 7->L _⦋3⦌){m:ℕ}(k:Fin 7)(a:Fin (m+1) →o Fin 3)(β:Fin (m+1) →o Fin 2):L _⦋m⦌:=if g0:∃i,a i=2∧β i=0 then L.map (zD (k3
   ⟨fun i=>di (a i) (β i),fun _ _ h=>jL (a.monotone h) (β.monotone h)⟩:⦋m⦌⟶⦋3⦌)) (T0 k)
 else if g1:∃i,a i=1∧β i=0 then L.map (zD (k3
   ⟨fun i=>de (a i) (β i),fun b d h=>jM (a.monotone h) (β.monotone h)
    (fun g=>mT (by have:=(β b).2;by_contra c;exact g0 ⟨b,g,mT (by change _<2 at* ;omega)⟩))
    (fun g=>mT (by have:=(β d).2;by_contra c;exact g0 ⟨d,g,mT (by change _<2 at* ;omega)⟩))⟩:
   ⦋m⦌⟶⦋3⦌)) (T1 k)
 else L.map (zD (k3
   ⟨fun i=>cU (a i) (β i),fun b d h=>jH (a.monotone h) (β.monotone h)
    (fun f=>by
     have:=(a b).2
     rcases(show(a b).1=0∨(a b).1=1∨(a b).1=2 by omega) with e|e|e
     exacts[mT e,mG (g1 ⟨b,mT e,f⟩),mG (g0 ⟨b,mT e,f⟩)])
    (fun f=>by
     have:=(a d).2
     rcases(show(a d).1=0∨(a d).1=1∨(a d).1=2 by omega) with e|e|e
     exacts[mT e,mG (g1 ⟨d,mT e,f⟩),mG (g0 ⟨d,mT e,f⟩)])⟩:
   ⦋m⦌⟶⦋3⦌)) (T2 k)
lemma aV{L:mP}{m d:ℕ}(x:L _⦋d+1⦌)(r:Fin (d+2))(f:Fin (m+1) →o Fin (d+2))(g:Fin (m+1) →o Fin (d+1))(a:∀i,f i=succAbove r (g i)):L.map (zD (k3 f:⦋m⦌⟶⦋d+1⦌)) x=L.map (zD (k3 g:⦋m⦌⟶⦋d⦌)) (L.δ r x):=by
 change _=L.map _ (L.map (lF r).op x);rw[<-z3,<-L.map_comp,<-op_comp];exact mR (fun u:⦋m⦌⟶⦋d+1⦌=>L.map u.op x) (kb (a))
lemma jp{L:mP}(T0 T1 T2:Fin 7->L _⦋3⦌)(M:∀k,L.δ 2 (T1 k)=L.δ 2 (T0 k))(N:∀k,L.δ 1 (T2 k)=L.δ 1 (T1 k)){A u:ℕ}(q:⦋u⦌⟶⦋A⦌)(k:Fin 7)(t:Fin (A+1) →o Fin 3)(β:Fin (A+1) →o Fin 2):cE T0 T1 T2 k (t.comp (j7 q)) (β.comp (j7 q))=L.map q.op (cE T0 T1 T2 k t β):=by
 have n:∀x:Fin 2,x=0∨x=1:=fun x=>by fin_cases x;exacts[mX rfl,mY rfl]
 have p:∀x:Fin 3,x=0∨x=1∨x=2:=fun x=>by{fin_cases x;exacts[mX rfl,mY (mX rfl),mY (mY rfl)]}
 dsimp only[cE];let a:=t.comp (j7 q);let b:=β.comp q.toOrderHom;have F:∀{w9 xX w6 w4} (i:Fin (u+1)) (j:Fin (A+1)),w9<w6->w4<xX->¬((a i=w9∧b i=xX)∧(t j=w6∧β j=w4)):=fun i j G H ⟨⟨ea1,eb1⟩,⟨ea2,eb2⟩⟩=>by
  rcases zL (j7 q i) j with h|h
  · exact mu (eb2▸eb1▸β.monotone h) H
  · exact mu (ea1▸ea2▸t.monotone h) G
 by_cases D:∃i,t i=2∧β i=0
 · rw[zO D];by_cases w:∃i,a i=2∧b i=0
   · rw[zO w,<-z3,<-L.map_comp];rfl
   · rw[zP w];obtain⟨J,I⟩:=D;have l:∀i,¬(a i=0∧b i=1):=fun i c=>F i J (by omega) (by omega) ⟨c,I⟩
     have B:∀i,¬(a i=1∧b i=1):=fun i c=>F i J (by omega) (by omega) ⟨c,I⟩
     have m:∀i,¬(a i=2∧b i=0):=fun i c=>w ⟨i,c⟩;by_cases r:∃i,a i=1∧b i=0
     · rw[zO r,<-z3,<-L.map_comp,<-op_comp];refine(aV (T1 k) 2 _ a fun i=>?_).trans ((mR _ (M k)).trans (aV (T0 k) 2 _ a fun i=>?_).symm)
       · change de (a i) (b i)=succAbove 2 (a i);rcases p (a i) with ea|ea|ea<;>rcases n (b i) with eb|eb
         exacts[by rw[ea,eb];rfl,mG (l i ⟨ea,eb⟩),by rw[ea,eb];rfl,mG (B i ⟨ea,eb⟩),mG (m i ⟨ea,eb⟩),by rw[ea,eb];rfl]
       · change di (a i) (b i)=succAbove 2 (a i);rcases p (a i) with ea|ea|ea<;>rcases n (b i) with eb|eb
         exacts[by rw[ea,eb];rfl,mG (l i ⟨ea,eb⟩),by rw[ea,eb];rfl,mG (B i ⟨ea,eb⟩),mG (m i ⟨ea,eb⟩),by rw[ea,eb];rfl]
     · rw[zP r,<-z3,<-L.map_comp,<-op_comp];have s:∀i,¬(a i=1∧b i=0):=fun i c=>r ⟨i,c⟩;have O:∀(x:L _⦋3⦌) (f:Fin (u+1) →o Fin 4) (y:Fin 4) (v:Fin 3),(∀i,f i=succAbove y (succAbove v (b i)))->L.map (zD (k3 f:⦋u⦌⟶⦋3⦌)) x=L.map (zD (k3 b:⦋u⦌⟶⦋1⦌)) (L.δ v (L.δ y x)):=fun x f y v Y=>(aV x y f ((j9 (lF v)) b) Y).trans (aV (L.δ y x) v ((j9 (lF v)) b) b fun _=>rfl)
       have W:L.δ 1 (L.δ 1 (T2 k))=L.δ 1 (L.δ 2 (T0 k)):=by{rw[N k,<-M k];exact(kL (kO (X:=L) (i:=(1:Fin 3)) (j:=(1:Fin 3)) (mU 1)) (T1 k)).symm}
       refine(O (T2 k) _ 1 1 fun i=>?_).trans ((mR _ W).trans (O (T0 k) _ 2 1 fun i=>?_).symm)
       · change cU (a i) (b i)=succAbove 1 (succAbove 1 (b i));rcases p (a i) with ea|ea|ea<;>rcases n (b i) with eb|eb
         exacts[by rw[ea,eb];rfl,mG (l i ⟨ea,eb⟩),mG (s i ⟨ea,eb⟩),mG (B i ⟨ea,eb⟩),mG (m i ⟨ea,eb⟩),by rw[ea,eb];rfl]
       · change di (a i) (b i)=succAbove 2 (succAbove 1 (b i));rcases p (a i) with ea|ea|ea<;>rcases n (b i) with eb|eb
         exacts[by rw[ea,eb];rfl,mG (l i ⟨ea,eb⟩),mG (s i ⟨ea,eb⟩),mG (B i ⟨ea,eb⟩),mG (m i ⟨ea,eb⟩),by rw[ea,eb];rfl]
 · have w:¬ ∃i,a i=2∧b i=0:=fun⟨i,c⟩=>D ⟨j7 q i,c⟩
   rw[zP D,zP w];by_cases E:∃i,t i=1∧β i=0
   · rw[zO E];by_cases r:∃i,a i=1∧b i=0
     · rw[zO r,<-z3,<-L.map_comp];rfl
     · rw[zP r,<-z3,<-L.map_comp,<-op_comp];obtain⟨T,S⟩:=E;have l:∀i,¬(a i=0∧b i=1):=fun i c=>F i T (by omega) (by omega) ⟨c,S⟩
       have s:∀i,¬(a i=1∧b i=0):=fun i c=>r ⟨i,c⟩;have m:∀i,¬(a i=2∧b i=0):=fun i c=>w ⟨i,c⟩
       let z:Fin (u+1) →o Fin 3:=⟨fun i=>if b i=0 then 0 else if a i=1 then 1 else 2,fun g d h=>by
        have G:=a.monotone h;have H:=b.monotone h;have Z:=l g;have u1:=s g;have u2:=m g;have v0:=l d;have v1:=s d;have v2:=m d;dsimp only;by_cases C:b g=0
        · rw[zM C];exact mx _
        · have V:b g=1:=(n (b g)).resolve_left C
          have R:b d≠0:=fun c=>C (mD (c▸H) (mx _));rw[zN C,zN R];by_cases Q:a d=2
          · rw[zN (show a d≠1 by rw[Q];exact fun c=>by cases c)];exact my _
          · have K:a d=1:=by
             rcases p (a d) with e|e|e
             exacts[mG (v0 ⟨e,(n (b d)).resolve_left R⟩),e,mG (Q e)]
            have U:a g=1:=by
             rcases p (a g) with e|e|e
             exacts[mG (Z ⟨e,V⟩),e,mG (mu (show(2:ℕ)≤1 by
              have:(a g).1≤(a d).1:=G;rw[e,K] at this;exact this) (by omega))]
            rw[zM U,zM K]⟩
       have P:∀i,z i=if b i=0 then 0 else if a i=1 then 1 else 2:=fun _=>rfl;refine(aV (T2 k) 1 _ z fun i=>?_).trans ((mR _ (N k)).trans (aV (T1 k) 1 _ z fun i=>?_).symm)
       · change cU (a i) (b i)=succAbove 1 (z i);rw[P];rcases p (a i) with ea|ea|ea<;>rcases n (b i) with eb|eb
         exacts[by rw[ea,eb];rfl,mG (l i ⟨ea,eb⟩),mG (s i ⟨ea,eb⟩),by rw[ea,eb];rfl,mG (m i ⟨ea,eb⟩),by rw[ea,eb];rfl]
       · change de (a i) (b i)=succAbove 1 (z i);rw[P];rcases p (a i) with ea|ea|ea<;>rcases n (b i) with eb|eb
         exacts[by rw[ea,eb];rfl,mG (l i ⟨ea,eb⟩),mG (s i ⟨ea,eb⟩),by rw[ea,eb];rfl,mG (m i ⟨ea,eb⟩),by rw[ea,eb];rfl]
   · rw[zP E,zP fun⟨i,c⟩=>E ⟨j7 q i,c⟩,<-z3,<-L.map_comp];rfl
lemma jD{L:mP}(y:Fin 7->L _⦋2⦌)(s:Fin 7->L _⦋1⦌)(q:Fin 7->L _⦋2⦌)(t:∀k,L.δ 0 (q k)=s (az k).2.1)(A B:Fin 7->L _⦋2⦌)(v:∀j,L.δ 0 (B j)=s j)(T0 T1 T2:Fin 7->L _⦋3⦌)(l:∀k,L.δ 3 (T0 k)=y k∧L.δ 0 (T0 k)=A (az k).2.1∧L.δ 1 (T0 k)=A (az k).2.2)(n:∀k,L.δ 3 (T1 k)=A (az k).1∧L.δ 0 (T1 k)=B (az k).2.1∧L.δ 2 (T1 k)=L.δ 2 (T0 k))(h:∀k,L.δ 3 (T2 k)=B (az k).1∧L.δ 0 (T2 k)=q k∧L.δ 2 (T2 k)=B (az k).2.2∧L.δ 1 (T2 k)=L.δ 1 (T1 k)){m:ℕ}(k:Fin 7)(r:Fin 3)(a β:Fin (m+1) →o Fin 2):cE T0 T1 T2 k ((j9 (lF r)) a) β=du A B (if r=2 then (az k).1 else if r=0 then (az k).2.1 else (az k).2.2) a β:=by
 have d:∀x:Fin 2,x=0∨x=1:=fun x=>by fin_cases x;exacts[mX rfl,mY rfl]
 have u:∀x:Fin 3,x=0∨x=1∨x=2:=fun x=>by{fin_cases x;exacts[mX rfl,mY (mX rfl),mY (mY rfl)]}
 dsimp only[cE,du];rcases u r with rfl|rfl|rfl
 · rw[zN (fun c:(0:Fin 3)=2=>by cases c),zM rfl];by_cases f:∃i,a i=1∧β i=0
   · rw[zO (let ⟨i,b,e⟩:=f;⟨i,show(a i).succ=2 by rw[b];rfl,e⟩),zM f,<-(l k).2.1];refine aV (T0 k) 0 _ _ fun i=>?_
     change di (a i).succ (β i)=succAbove 0 (if a i=0 then 0 else if β i=0 then 1 else 2);rcases d (a i) with eg|eg<;>rcases d (β i) with eb|eb <;>(rw[eg,eb];rfl)
   · rw[zP fun⟨i,b,e⟩=>f ⟨i,Fin.succ_injective _ b,e⟩,zN f];by_cases g:∃i,a i=0∧β i=0
     · rw[zO (let ⟨i,b,e⟩:=g;⟨i,show(a i).succ=1 by rw[b];rfl,e⟩),<-(n k).2.1];refine aV (T1 k) 0 _ _ fun i=>?_
       change de (a i).succ (β i)=succAbove 0 (if β i=0 then 0 else if a i=0 then 1 else 2);rcases d (a i) with eg|eg<;>rcases d (β i) with eb|eb
       exacts[by rw[eg,eb];rfl,by rw[eg,eb];rfl,mG (f ⟨i,eg,eb⟩),by rw[eg,eb];rfl]
     · rw[zP fun⟨i,b,e⟩=>g ⟨i,Fin.succ_injective _ b,e⟩];have p:∀i,β i=1:=fun i=>by
        rcases d (a i) with eg|eg<;>rcases d (β i) with eb|eb
        exacts[mG (g ⟨i,eg,eb⟩),eb,mG (f ⟨i,eg,eb⟩),eb]
       refine((aV (T2 k) 0 _ ((j9 (lF (0:Fin 3))) a) fun i=>?_).trans (aV (L.δ 0 (T2 k)) 0 _ a fun _=>rfl)).trans ((mR _ ((mR (L.δ 0) (h k).2.1).trans ((t k).trans (v _).symm))).trans (aV (B _) 0 _ a fun i=>?_).symm)
       · change cU (a i).succ (β i)=succAbove 0 (succAbove 0 (a i));rw[p i];rcases d (a i) with eg|eg <;>(rw[eg];rfl)
       · change(if β i=0 then (0:Fin 3) else if a i=0 then 1 else 2)=succAbove 0 (a i);rw[p i];rcases d (a i) with eg|eg <;>(rw[eg];rfl)
 · rw[zN (fun c:(1:Fin 3)=2=>by cases c),zN (fun c:(1:Fin 3)=0=>by cases c)];have w:¬ ∃i,((j9 (lF (1:Fin 3))) a) i=1∧β i=0:=fun⟨i,c,_⟩=>l4 1 (a i) c;by_cases f:∃i,a i=1∧β i=0
   · rw[zO (let ⟨i,b,e⟩:=f;⟨i,show succAbove 1 (a i)=2 by rw[b];rfl,e⟩),zM f,<-(l k).2.2];refine aV (T0 k) 1 _ _ fun i=>?_
     change di (succAbove 1 (a i)) (β i)=succAbove 1 (if a i=0 then 0 else if β i=0 then 1 else 2);rcases d (a i) with eg|eg<;>rcases d (β i) with eb|eb <;>(rw[eg,eb];rfl)
   · rw[zP fun⟨i,b,e⟩=>f ⟨i,by
     rcases d (a i) with eg|eg
     · change succAbove 1 (a i)=2 at b;rw[eg] at b;cases b
     · exact eg,e⟩,zP w,zN f,<-(h k).2.2.1]
     refine aV (T2 k) 2 _ _ fun i=>?_
     change cU (succAbove 1 (a i)) (β i)=succAbove 2 (if β i=0 then 0 else if a i=0 then 1 else 2);rcases d (a i) with eg|eg<;>rcases d (β i) with eb|eb
     exacts[by rw[eg,eb];rfl,by rw[eg,eb];rfl,mG (f ⟨i,eg,eb⟩),by rw[eg,eb];rfl]
 · rw[zM rfl,zP fun⟨i,c,_⟩=>l4 2 (a i) c];by_cases g:∃i,a i=1∧β i=0
   · rw[zO (let ⟨i,b,e⟩:=g;⟨i,show succAbove 2 (a i)=1 by rw[b];rfl,e⟩),zM g,<-(n k).1];refine aV (T1 k) 3 _ _ fun i=>?_
     change de (succAbove 2 (a i)) (β i)=succAbove 3 (if a i=0 then 0 else if β i=0 then 1 else 2);rcases d (a i) with eg|eg<;>rcases d (β i) with eb|eb <;>(rw[eg,eb];rfl)
   · rw[zP fun⟨i,b,e⟩=>g ⟨i,by
     rcases d (a i) with eg|eg
     · change succAbove 2 (a i)=1 at b;rw[eg] at b;cases b
     · exact eg,e⟩,zN g,<-(h k).1]
     refine aV (T2 k) 3 _ _ fun i=>?_
     change cU (succAbove 2 (a i)) (β i)=succAbove 3 (if β i=0 then 0 else if a i=0 then 1 else 2);rcases d (a i) with eg|eg<;>rcases d (β i) with eb|eb
     exacts[by rw[eg,eb];rfl,by rw[eg,eb];rfl,mG (g ⟨i,eg,eb⟩),by rw[eg,eb];rfl]
lemma jl{L:mP}(b:L _⦋0⦌)(h:Fin 7->L _⦋1⦌)(p:∀j,L.δ 1 (h j)=b)(n:∀j,L.δ 0 (h j)=b)(A B:Fin 7->L _⦋2⦌)(q:∀j,L.δ 0 (A j)=L.σ 0 b)(r:∀j,L.δ 2 (B j)=L.σ 0 b)(l:∀j,L.δ 0 (B j)=h j){m:ℕ}(j:Fin 7)(a β:Fin (m+1) →o Fin 2)(v:¬(a 0=0∧a (last m)=1)):du A B j a β=L.map (k7 ⦋m⦌ ⦋0⦌ 0).op b:=by
 have d:∀x:Fin 2,x=0∨x=1:=fun x=>by fin_cases x;exacts[mX rfl,mY rfl]
 have t:(∀i,a i=0)∨(∀i,a i=1):=by
  rcases d (a 0) with g0|g0
  · left;intro i;rcases d (a (last m)) with gl|gl
    · exact mD (gl▸a.monotone (my i)) (mx _)
    · exact mG (v ⟨g0,gl⟩)
  · right;intro i;exact mD (my _) (g0▸a.monotone (mx i))
 dsimp only[du];rcases t with k|h1
 · rw[zN fun⟨i,u,_⟩=>by cases (k i).symm.trans u];by_cases s:∃i,β i=0
   · refine(aV (B j) 2 _ β fun i=>?_).trans ?_
     · change(if β i=0 then (0:Fin 3) else if a i=0 then 1 else 2)=succAbove 2 (β i);rw[k i];rcases d (β i) with eb|eb <;>(rw[eb];rfl)
     · rw[r j];exact(kL (L.map_comp _ _).symm b).trans (mR (fun f:⦋m⦌⟶⦋0⦌=>L.map f.op b) (lL _ _))
   · have e:∀i,β i=1:=fun i=>(d (β i)).resolve_left fun c=>s ⟨i,c⟩
     refine((aV (B j) 0 _ (aG 0) fun i=>?_).trans (aV (L.δ 0 (B j)) 1 _ (aG 0) fun _=>rfl)).trans ?_
     · change(if β i=0 then (0:Fin 3) else if a i=0 then 1 else 2)=1;rw[e i,k i];rfl
     · rw[l j,p j];rfl
 · by_cases g:∃i,a i=1∧β i=0
   · rw[zM g];refine(aV (A j) 0 _ β fun i=>?_).trans ?_
     · change(if a i=0 then (0:Fin 3) else if β i=0 then 1 else 2)=succAbove 0 (β i);rw[h1 i];rcases d (β i) with eb|eb <;>(rw[eb];rfl)
     · rw[q j];exact(kL (L.map_comp _ _).symm b).trans (mR (fun f:⦋m⦌⟶⦋0⦌=>L.map f.op b) (lL _ _))
   · rw[zN g];have e:∀i,β i=1:=fun i=>(d (β i)).resolve_left fun c=>g ⟨i,h1 i,c⟩;refine((aV (B j) 0 _ (aG 1) fun i=>?_).trans (aV (L.δ 0 (B j)) 0 _ (aG 0) fun _=>rfl)).trans ?_
     · change(if β i=0 then (0:Fin 3) else if a i=0 then 1 else 2)=2;rw[e i,h1 i];rfl
     · rw[l j,n j];rfl
lemma gT{L:mP}(b:L _⦋0⦌)(e t:Fin 7->L _⦋1⦌)(cB:∀j,L.δ 1 (e j)=b)(cA:∀j,L.δ 0 (e j)=b)(U:∀j,L.δ 1 (t j)=b)(T:∀j,L.δ 0 (t j)=b)(C z:Fin 7->L _⦋2⦌)(bL:∀k,L.δ 2 (C k)=e (az k).1)(bd:∀k,L.δ 0 (C k)=e (az k).2.1)(bs:∀k,L.δ 1 (C k)=e (az k).2.2)(ar:∀k,L.δ 2 (z k)=t (az k).1)(S:∀k,L.δ 0 (z k)=t (az k).2.1)(ak:∀k,L.δ 1 (z k)=t (az k).2.2)(A B:Fin 7->L _⦋2⦌)(cn:∀j,L.δ 2 (A j)=e j)(ck:∀j,L.δ 0 (A j)=L.σ 0 b)(cs:∀j,L.δ 2 (B j)=L.σ 0 b)(J:∀j,L.δ 0 (B j)=t j)(cp:∀j,L.δ 1 (A j)=L.δ 1 (B j))(T0 T1 T2:Fin 7->L _⦋3⦌)(X:∀k,L.δ 3 (T0 k)=C k∧L.δ 0 (T0 k)=A (az k).2.1∧L.δ 1 (T0 k)=A (az k).2.2)(Y:∀k,L.δ 3 (T1 k)=A (az k).1∧L.δ 0 (T1 k)=B (az k).2.1∧L.δ 2 (T1 k)=L.δ 2 (T0 k))(K:∀k,L.δ 3 (T2 k)=B (az k).1∧L.δ 0 (T2 k)=z k∧L.δ 2 (T2 k)=B (az k).2.2∧L.δ 1 (T2 k)=L.δ 1 (T1 k)):∃H:ax⊗Δ[1]⟶L,ι₀≫H=dk b e cB cA C bL bd bs∧ι₁≫H=dk b t U T z ar S ak∧((mF (.pt:ax _⦋0⦌):Δ[0]⟶ax)▷Δ[1])≫H=mF b:=by
 have ai:∀{G q}(l:⦋q⦌⟶⦋G⦌) j (a d:Fin (G+1) →o Fin 2),du A B j (a.comp (j7 l)) (d.comp (j7 l))=L.map l.op (du A B j a d):=fun{G q} l j a d=>by
  dsimp only[du];split_ifs with N Z Z
  · rw[<-z3,<-L.map_comp];rfl
  · exact(Z (let ⟨i,h⟩:=N;⟨j7 l i,h⟩)).elim
  · have cd:∀i,¬(a (j7 l i)=0∧d (j7 l i)=1):=fun i ⟨a0,b1⟩=>by
     obtain⟨b2,M,b0⟩:=Z;rcases zL (j7 l i) b2 with h|h
     · have q:d (j7 l i)≤d b2:=d.monotone h;rw[b1,b0] at q;exact mW q (by decide)
     · have q:a b2≤a (j7 l i):=a.monotone h;rw[M,a0] at q;exact mW q (by decide)
    have R:∀i,a (j7 l i)=d (j7 l i):=fun i=>by{have O:¬(a (j7 l i)=1∧d (j7 l i)=0):=fun c=>N ⟨i,c⟩;have P:=cd i;generalize a (j7 l i)=u at O P;generalize d (j7 l i)=v at O P;fin_cases u<;>fin_cases v;exacts[rfl,mG (P ⟨rfl,rfl⟩),mG (O ⟨rfl,rfl⟩),rfl]}
    let F:⦋q⦌⟶⦋1⦌:=k3 (d.comp (j7 l));have W:∀(u v:Fin (q+1) →o Fin 2),(∀i,u i=d (j7 l i))->(∀i,v i=d (j7 l i))->∀s:L _⦋2⦌,L.map (k3 ⟨fun i=>if u i=0 then (0:Fin 3) else if v i=0 then 1 else 2,fun _ _ h=>h7 (u.monotone h) (v.monotone h)⟩:⦋q⦌⟶⦋2⦌).op s=L.map F.op (L.δ 1 s):=fun u v hu hv s=>by
     change _=L.map F.op (L.map (lF 1).op s);rw[<-z3,<-L.map_comp,<-op_comp];exact mR (fun f:⦋q⦌⟶⦋2⦌=>L.map f.op s) (kb (fun i=>by
      change(if u i=0 then (0:Fin 3) else if v i=0 then 1 else 2)=succAbove 1 (d (j7 l i));rw[hu i,hv i];generalize d (j7 l i)=w;fin_cases w<;>rfl))
    rw[W (d.comp (j7 l)) (a.comp (j7 l)) (fun _=>rfl) R (B j),<-cp j];exact((W (a.comp (j7 l)) (d.comp (j7 l)) R (fun _=>rfl) (A j)).symm.trans (kL (L.map_comp (k3 ⟨fun i=>if a i=0 then (0:Fin 3) else if d i=0 then 1 else 2,fun _ _ h=>h7 (a.monotone h) (d.monotone h)⟩:⦋G⦌⟶⦋2⦌).op l.op) (A j)))
  · rw[<-z3,<-L.map_comp];rfl
 have Q:=fun{m} j (a d:Fin (m+1) →o Fin 2)=>jl b t U T A B ck cs J j a d;have D:=fun{m} k r (F d:Fin (m+1) →o Fin 2)=>jD C t z S A B J T0 T1 T2 X Y K k r F d;let x:∀{m},bf m->(Fin (m+1) →o Fin 2)->L _⦋m⦌
  | m,.pt,_=>L.map (k7 ⦋m⦌ ⦋0⦌ 0).op b
  | _,.ao j a _ _,d=>du A B j a d
  | _,.ap k a _ _ _,d=>cE T0 T1 T2 k a d
 refine⟨
  {app:=fun⟨n⟩=>ml fun xy=>by induction n using lr with|_ m=>exact x xy.1 (j7 (mN xy.2)),naturality:=fun⟨wB⟩ ⟨wC⟩ l=>kQ _ _ fun⟨s,y⟩=>by
    induction wB using lr with|_ G=>
    induction wC using lr with|_ q=>
    let d:=(j7 (mN y));let β':=d.comp (j7 l.unop);cases s with
    | pt=>exact(mR (fun f:⦋q⦌⟶⦋0⦌=>L.map f.op b) (lL _ _)).trans (kL (L.map_comp _ l) b)
    | ao j a a0 a1=>
     show x (aJ (j7 l.unop) (.ao j a a0 a1)) β'=L.map l.unop.op (du A B j a d);rw[<-ai l.unop j a d];dsimp only[aJ];split_ifs with g;exacts[rfl,(Q j _ β' g).symm]
    | ap k a a0 a1 a2=>
     show x (aJ (j7 l.unop) (.ap k a a0 a1 a2)) β'=L.map l.unop.op (cE T0 T1 T2 k a d);rw[<-jp T0 T1 T2 (fun k=>(Y k).2.2) (fun k=>(K k).2.2.2) l.unop k a d];let p:=a.comp (j7 l.unop);dsimp only[aJ];split_ifs with b3 c1 V I
     · rfl
     · refine kk (D k 1 ⟨_,j5 0 (mX rfl)⟩ β') (mR (cE T0 T1 T2 k · β') (ka (fun i=>?_)))
       have h:=fun e=>c1 ⟨i,e⟩;change succAbove 1 (if p i=0 then 0 else 1)=p i;generalize p i=u at h;fin_cases u<;>first|rfl|exact(h rfl).elim
     · refine kk (D k 2 ⟨_,j5 0 (mX rfl)⟩ β') (mR (cE T0 T1 T2 k · β') (ka (fun i=>?_)))
       have h:(p i).1≤1:=by{have q:p i≤p (last q):=p.monotone (my i);rw[V.2] at q;exact q};change succAbove 2 (if p i=0 then 0 else 1)=p i;generalize e:p i=u;rw[e] at h;fin_cases u;exacts[rfl,rfl,mG (by revert h;decide)]
     · refine kk (D k 0 ⟨_,j5 1 (mY fun i=>I.1▸p.monotone (mx i))⟩ β') (mR (cE T0 T1 T2 k · β') (ka (fun i=>?_)))
       have h:1≤(p i).1:=by{have q:p 0≤p i:=p.monotone (mx i);rw[I.1] at q;exact q};change succAbove 0 (if p i=1 then 0 else 1)=p i;generalize e:p i=u;rw[e] at h;fin_cases u;exacts[mG (by revert h;decide),rfl,rfl]
     · have he:p 0=p (last q):=by
        have:=p.monotone (mx (last q));generalize e0:p 0=u at* ;generalize e1:p (last q)=v at*;fin_cases u<;>fin_cases v<;>first|rfl|exact(V ⟨e0,e1⟩).elim|exact(b3 ⟨e0,e1⟩).elim|exact(I ⟨e0,e1⟩).elim|omega
       have hc:∀i,p i=p 0:=fun i=>mD (he▸p.monotone (my i)) (p.monotone (mx i));have E:∀(r:Fin 3)(c:Fin 2),r.succAbove c=p 0->L.map (k7 ⦋q⦌ ⦋0⦌ 0).op b=cE T0 T1 T2 k p β':=fun r c hr=>kk ((D k r (aG c) β').trans (Q _ _ β' fun⟨h0,h1⟩=>by cases kk h0 h1))
        (mR (cE T0 T1 T2 k · β') (ka (fun i=>hr.trans (hc i).symm)))
       generalize p 0=v at E;fin_cases v;exacts[E 2 0 rfl,E 2 1 rfl,E 0 1 rfl]},kc (fun⟨n⟩=>fun s=>by
     induction n using lr with|_ m=>cases s with
     | pt=>rfl
     | ao j a _ M=>show du A B j a _=_;dsimp only[du];rw[zM ⟨last m,M,rfl⟩];exact(aV (A j) 2 _ a fun i=>by change(if a i=0 then 0 else if(0:Fin 2)=0 then 1 else 2)=_;generalize a i=u;fin_cases u<;>rfl).trans (mR _ (cn j))
     | ap k a _ _ a2=>show cE T0 T1 T2 k a _=_;dsimp only[cE];rw[zO ⟨last m,a2,rfl⟩];exact(aV (T0 k) 3 _ a fun i=>by change di (a i) 0=_;generalize a i=u;fin_cases u<;>rfl).trans (mR _ (X k).1)),kc (fun⟨n⟩=>fun s=>by
     induction n using lr with|_ m=>cases s with
     | pt=>rfl
     | ao j a _ _=>show du A B j a _=_;dsimp only[du];rw[zN (fun⟨_,_,c⟩=>by cases c)];exact(aV (B j) 0 _ a fun i=>by change(if(1:Fin 2)=0 then 0 else if a i=0 then 1 else 2)=_;generalize a i=u;fin_cases u<;>rfl).trans (mR _ (J j))
     | ap k a _ _ _=>show cE T0 T1 T2 k a _=_;dsimp only[cE];rw[zP (fun⟨_,_,c⟩=>by cases c),zP (fun⟨_,_,c⟩=>by cases c)];exact(aV (T2 k) 0 _ a fun i=>by change cU (a i) 1=_;generalize a i=u;fin_cases u<;>rfl).trans (mR _ (K k).2.1)),kc (fun⟨n⟩=>fun _=>by induction n using lr with|_ _=>rfl)⟩
lemma ee(W:mP)[W.KanComplex](b:W _⦋0⦌)(d:Fin 7->(aM W b) _⦋2⦌)(q:∀k,(aM W b).δ 2 (d k)=(aM W b).σ 0 (aP W b))(z:∀k,(aM W b).δ 0 (d k)=(aM W b).σ 0 (aP W b))(A:∀k,(aM W b).δ 1 (d k)=(aM W b).σ 0 (aP W b)):∃wH:ax⊗Δ[1]⟶aM W b,ι₀≫wH=dk (aP W b) (fun _=>(aM W b).σ 0 (aP W b)) (fun _=>kL (kz (X:=aM W b) (i:=(0:Fin 1))) _)
  (fun _=>kL (ky (X:=aM W b) (i:=(0:Fin 1))) _)
  d q z A∧ι₁≫wH=mF (aP W b):=by
 let L:mP:=aM W b;let bL:L _⦋0⦌:=aP W b;let b1:L _⦋1⦌:=L.σ 0 bL;let b2:L _⦋2⦌:=L.map (k7 ⦋2⦌ ⦋0⦌ 0).op bL;let F:L _⦋3⦌:=L.map (k7 ⦋3⦌ ⦋0⦌ 0).op bL;have o:L.δ 1 b1=bL:=kL (kz (X:=L) (i:=(0:Fin 1))) bL;have w:L.δ 0 b1=bL:=kL (ky (X:=L) (i:=(0:Fin 1))) bL;have e:∀r:Fin 3,L.δ r b2=b1:=fun r=>(kL (L.map_comp _ _).symm bL).trans (mR (fun f:⦋1⦌⟶⦋0⦌=>L.map f.op bL) (lL _ _));have p:∀r:Fin 4,L.δ r F=b2:=fun r=>(kL (L.map_comp _ _).symm bL).trans (mR (fun f:⦋2⦌⟶⦋0⦌=>L.map f.op bL) (lL _ _));have y:L.σ 1 b1=b2:=(kL (L.map_comp _ _).symm bL).trans (mR (fun f:⦋2⦌⟶⦋0⦌=>L.map f.op bL) (lL _ _))
 let R:Fin 7->dB (aM L bL) (aP L bL):=fun k=>⟨(⟨d k,(mR (fun f:⦋0⦌⟶⦋2⦌=>L.map f.op (d k)) (show k7 ⦋0⦌ ⦋2⦌ 0=lF (1:Fin 2)≫lF (2:Fin 3) from kb (fun x=>by
  fin_cases x;rfl))).trans ((kL (L.map_comp (lF (2:Fin 3)).op
  (lF (1:Fin 2)).op) (d k)).trans ((mR (L.δ 1) (q k)).trans o)),(z k).trans (mR (fun f:⦋1⦌⟶⦋0⦌=>L.map f.op bL)
   (lL (lG (0:Fin 1)) (k7 ⦋1⦌ ⦋0⦌ 0)))⟩:
   aA L bL 1),bA (by
   have B:L.map (mt (lF (1:Fin 2))).op (d k)=L.δ 2 (d k):=mR (fun f:⦋1⦌⟶⦋2⦌=>L.map f.op (d k)) (kb (fun x=>by fin_cases x<;>rfl))
   exact B.trans (q k)),bA (by
   have B:L.map (mt (lF (0:Fin 2))).op (d k)=L.δ 1 (d k):=mR (fun f:⦋1⦌⟶⦋2⦌=>L.map f.op (d k)) (kb (fun x=>by fin_cases x<;>rfl))
   exact B.trans (A k))⟩
 let yG:Fin 7->dT (aM L bL) (aP L bL):=fun k=>zC (aL _ _) (R k);have O:∀j:Fin 7,∃c:dB (aM L bL) (aP L bL),(zC (aL _ _) c:dT (aM L bL) (aP L bL))= ∏ l:Fin 7,(yG l) ^ (b4 j l):=fun j=>Quotient.exists_rep _
 choose γLoop hγ using O;let h:Fin 7->dT (aM L bL) (aP L bL):=fun j=>zC (aL _ _) (γLoop j)
 have U:∀k:Fin 7,(∏ j:Fin 7,(h j) ^ (bH k j))=yG k:=fun k=>by
  have Q:(∏ j:Fin 7,(h j) ^ (bH k j))= ∏ l:Fin 7,∏ j:Fin 7,(yG l) ^ (bH k j*b4 j l):=by
   rw[Finset.prod_comm];refine Finset.prod_congr rfl fun j _=>?_
   dsimp only[h];rw[hγ j,<-Finset.prod_zpow];exact Finset.prod_congr rfl fun l _=>by rw[<-zpow_mul,mul_comm]
  rw[Q];have N:(∏ l:Fin 7,∏ j:Fin 7,(yG l) ^ (bH k j*b4 j l))= ∏ l:Fin 7,(yG l) ^ (if k=l then (1:ℤ) else 0):=Finset.prod_congr rfl fun l _=>by
   rw[<-fC.1 k l];induction (Finset.univ:Finset (Fin 7)) using Finset.cons_induction with
   | empty=>simp
   | cons a u ha ih=>rw[Finset.prod_cons,Finset.sum_cons,zpow_add,ih]
  rw[N];simp
 have P:∀k:Fin 7,h (az k).1*h (az k).2.1=yG k*h (az k).2.2:=fun k=>by
  rw[<-U k];have V:∀u:dT (aM L bL) (aP L bL),u ^ (2:ℤ)=u*u:=zpow_two;have g:∀u v:dT (aM L bL) (aP L bL),u*v ⁻¹*v=u:=fun u v=>by rw[y2,inv_mul_cancel,y1]
  have E:∀u v:dT (aM L bL) (aP L bL),u*v=v*u:=(fx L bL).mul_comm;fin_cases k <;>
   (dsimp only[az];rw[Fin.prod_univ_seven]
    dsimp only[bH,Matrix.cons_val,Matrix.vecHead,Matrix.vecTail,Fin.isValue];simp only[zpow_zero,zpow_one,zpow_neg,V,one_mul,y1])
  exacts[(g _ _).symm,(g _ _).symm,(g _ _).symm,(g _ _).symm,(E _ _).trans (g _ _).symm,(E _ _).trans (g _ _).symm,(g _ _).symm]
 have I:∀k:Fin 7,∃t:L _⦋3⦌,L.δ 0 t=(aA.val (γLoop (az k).2.1).1)∧L.δ 1 t=(aA.val (γLoop (az k).2.2).1)∧L.δ 2 t=(aA.val (γLoop (az k).1).1)∧L.δ 3 t=d k:=fun k=>hW (P k)
 choose T0' hT0' using I;let A':Fin 7->L _⦋2⦌:=fun j=>(aA.val (γLoop j).1);have S:∀j,L.δ 2 (A' j)=b1:=fun j=>(mR (fun f:⦋1⦌⟶⦋2⦌=>L.map f.op (A' j)) (kb (fun x=>by fin_cases x<;>rfl))).trans (mR aA.val (γLoop j).2.1)
 have C:∀j,L.δ 0 (A' j)=b1:=fun j=>(aA.d0 (γLoop j).1).trans (mR (fun f:⦋1⦌⟶⦋0⦌=>L.map f.op bL) (lL _ _));have D:∀j,L.δ 1 (A' j)=b1:=fun j=>(mR (fun f:⦋1⦌⟶⦋2⦌=>L.map f.op (A' j)) (kb (fun x=>by fin_cases x<;>rfl))).trans (mR aA.val (γLoop j).2.2)
 have y:L.σ 1 b1=b2:=(kL (L.map_comp _ _).symm bL).trans (mR (fun f:⦋2⦌⟶⦋0⦌=>L.map f.op bL) (lL _ _));let T1':Fin 7->L _⦋3⦌:=fun k=>L.σ 2 (A' (az k).1);have T:∀k,L.δ 3 (T1' k)=A' (az k).1∧L.δ 0 (T1' k)=b2∧L.δ 2 (T1' k)=L.δ 2 (T0' k):=fun k=>⟨kL (kz (X:=L) (i:=(2:Fin 3))) _,(kL (show L.σ (2:Fin 3)≫L.δ (0:Fin 4)=L.δ (0:Fin 3)≫L.σ (1:Fin 2) from kk (L.map_comp _ _) ((mR (fun f:⦋2⦌⟶⦋2⦌=>L.map f.op) (kb (fun x=>by fin_cases x<;>rfl))).trans (L.map_comp _ _))) _).trans ((mR (L.σ 1) (C _)).trans y),(kL (ky (X:=L) (i:=2)) _).trans (hT0' k).2.2.1.symm⟩
 have J:∀k,L.δ 1 (T1' k)=b2:=fun k=>(kL (show L.σ (2:Fin 3)≫L.δ (1:Fin 4)=L.δ (1:Fin 3)≫L.σ (1:Fin 2) from kk (L.map_comp _ _) ((mR (fun f:⦋2⦌⟶⦋2⦌=>L.map f.op) (kb (fun x=>by fin_cases x<;>rfl))).trans (L.map_comp _ _))) _).trans ((mR (L.σ 1) (D _)).trans y)
 obtain⟨M,K,H,_⟩:=gT bL (fun _=>b1) (fun _=>b1) (fun _=>o) (fun _=>w) (fun _=>o) (fun _=>w) d (fun _=>b2) q z A (fun _=>e 2) (fun _=>e 0) (fun _=>e 1) A' (fun _=>b2) S C (fun _=>e 2) (fun _=>e 0) (fun j=>(D j).trans (e 1).symm) T0' T1' (fun _=>F) (fun k=>⟨(hT0' k).2.2.2,(hT0' k).1,(hT0' k).2.1⟩) T (fun k=>⟨p 3,p 0,p 2,(p 1).trans (J k).symm⟩);have G:dk bL (fun _=>b1) (fun _=>o) (fun _=>w) (fun _=>b2) (fun _=>e 2) (fun _=>e 0) (fun _=>e 1)=mF bL:=kc (fun⟨n⟩=>fun s=>by
  induction n using lr with|_ m=>
  cases s with
  | pt=>rfl
  | ao j α _ _=>exact(kL (L.map_comp _ _).symm bL).trans (mR (fun f:⦋m⦌⟶⦋0⦌=>L.map f.op bL) (lL _ _))
  | ap k α _ _ _=>exact(kL (L.map_comp _ _).symm bL).trans (mR (fun f:⦋m⦌⟶⦋0⦌=>L.map f.op bL) (lL _ _)))
 exact⟨M,K,H.trans G⟩
lemma em(W:mP)[W.KanComplex](a:W _⦋0⦌)(g:ax⟶aM W a)(e:Fin 7->(aM W a) _⦋1⦌)(F:∀j,(aM W a).δ 1 (e j)=aP W a)(E:∀j,(aM W a).δ 0 (e j)=aP W a)(o:Fin 7->(aM W a) _⦋2⦌)(B:∀k,(aM W a).δ 2 (o k)=e (az k).1)(y:∀k,(aM W a).δ 0 (o k)=e (az k).2.1)(z:∀k,(aM W a).δ 1 (o k)=e (az k).2.2)(O:dk (aP W a) e F E o B y z=g)(A:Fin 7->(aM W a) _⦋2⦌)(b:∀j,(aM W a).δ 2 (A j)=e j∧(aM W a).δ 0 (A j)=(aM W a).σ 0 (aP W a)∧(aM W a).δ 1 (A j)=(aM W a).σ 0 (aP W a)):∃(G:ax⟶aM W a) (w7 wH:ax⊗Δ[1]⟶aM W a),ι₀≫w7=g∧ι₁≫w7=G∧ι₀≫wH=G∧ι₁≫wH=mF (aP W a):=by
 let L:mP:=aM W a;let bL:L _⦋0⦌:=aP W a;let b1:L _⦋1⦌:=L.σ 0 bL;let m:L _⦋2⦌:=L.map (k7 ⦋2⦌ ⦋0⦌ 0).op bL;have D:L.δ 1 b1=bL:=kL (kz (X:=L) (i:=(0:Fin 1))) bL;have C:L.δ 0 b1=bL:=kL (ky (X:=L) (i:=(0:Fin 1))) bL;have d:∀r:Fin 3,L.δ r m=b1:=fun _=>(kL (L.map_comp _ _).symm bL).trans (mR (fun f:⦋1⦌⟶⦋0⦌=>L.map f.op bL) (lL _ _));have h:∀{n:ℕ} (i j:Fin (n+2)),i≤j->∀x:L _⦋n+2⦌,L.δ i (L.δ j.succ x)=L.δ j (L.δ i.castSucc x):=fun i j l x=>kL (kO (X:=L) l) x
 have K:∀k:Fin 7,∃t:L _⦋3⦌,L.δ 3 t=o k∧L.δ 0 t=A (az k).2.1∧L.δ 1 t=A (az k).2.2:=fun k=>by
  let f:∀r:Fin 4,r≠2->L _⦋2⦌:=fun r _=>if r=0 then A (az k).2.1 else if r=1 then A (az k).2.2 else o k
  obtain⟨t,c⟩:=dL 2 f (fun i j l q s=>by
   fin_cases i<;>fin_cases j<;>simp at l q s<;>dsimp[f]
   · exact((b _).2.1).trans ((b _).2.1).symm
   · exact(y k).trans (b _).1.symm
   · exact(z k).trans (b _).1.symm)
  exact⟨t,c 3 (by omega),c 0 (by omega),c 1 (by omega)⟩
 choose T0 hT0 using K;have M:∀k:Fin 7,∃t:L _⦋3⦌,L.δ 3 t=A (az k).1∧L.δ 0 t=m∧L.δ 2 t=L.δ 2 (T0 k):=fun k=>by
  let f:∀r:Fin 4,r≠1->L _⦋2⦌:=fun r _=>if r=0 then m else if r=2 then L.δ 2 (T0 k) else A (az k).1
  obtain⟨t,c⟩:=dL 1 f (fun i j l q s=>by
   fin_cases i<;>fin_cases j<;>simp at l q s<;>dsimp[f]
   · exact(h 0 1 (mx 1) (T0 k)).trans ((mR (L.δ 1) (hT0 k).2.1).trans (((b _).2.2).trans (d 1).symm))
   · rw[(b _).2.1,d]
   · exact(kk (h 2 2 (mU 2) (T0 k)) ((mR (L.δ 2) (hT0 k).1).trans ((B k).trans (b _).1.symm))).symm)
  exact⟨t,c 3 (by omega),c 0 (by omega),c 2 (by omega)⟩
 choose T1 hT1 using M;have N:∀k:Fin 7,∃t:L _⦋3⦌,L.δ 3 t=m∧L.δ 2 t=m∧L.δ 1 t=L.δ 1 (T1 k):=fun k=>by
  let f:∀r:Fin 4,r≠0->L _⦋2⦌:=fun r _=>if r=1 then L.δ 1 (T1 k) else m
  obtain⟨t,c⟩:=dL 0 f (fun i j l q s=>by
   fin_cases i<;>fin_cases j<;>simp at l q s<;>dsimp[f]
   · exact(kk (h 1 1 (mU 1) (T1 k)) ((mR (L.δ 1) (hT1 k).2.2).trans ((h 1 1 (mU 1) (T0 k)).trans ((mR (L.δ 1) (hT0 k).2.2).trans (((b _).2.2).trans (d 1).symm))))).symm
   · exact(kk (h 1 2 (my 1) (T1 k)) ((mR (L.δ 1) (hT1 k).1).trans (((b _).2.2).trans (d 1).symm))).symm)
  exact⟨t,c 3 (by omega),c 2 (by omega),c 1 (by omega)⟩
 choose T2 hT2 using N;let p:Fin 7->L _⦋2⦌:=fun k=>L.δ 0 (T2 k);have w:∀k,L.δ 2 (p k)=b1:=fun k=>kk (h 0 2 (mx 2) (T2 k)) ((mR (L.δ 0) (hT2 k).1).trans (d 0));have u:∀k,L.δ 0 (p k)=b1:=fun k=>kk (h 0 0 (mU 0) (T2 k)) ((mR (L.δ 0) (hT2 k).2.2).trans ((h 0 0 (mU 0) (T1 k)).trans ((mR (L.δ 0) (hT1 k).2.1).trans (d 0))));have v:∀k,L.δ 1 (p k)=b1:=fun k=>kk (h 0 1 (mx 1) (T2 k)) ((mR (L.δ 0) (hT2 k).2.1).trans (d 0));obtain⟨J,I,H,_⟩:=gT bL e (fun _=>b1) F E (fun _=>D) (fun _=>C) o p B y z w u v A (fun _=>m) (fun j=>(b j).1) (fun j=>(b j).2.1) (fun _=>d 2) (fun _=>d 0) (fun j=>((b j).2.2).trans (d 1).symm) T0 T1 T2 hT0 hT1 (fun k=>⟨(hT2 k).1,rfl,(hT2 k).2.1,(hT2 k).2.2⟩)
 suffices hstep2:∃wH:ax⊗Δ[1]⟶L,ι₀≫wH=dk bL (fun _=>b1) (fun _=>D) (fun _=>C) p w u v∧ι₁≫wH=mF bL from
  let ⟨wH,h20,xB⟩:=hstep2;⟨_,J,wH,I.trans O,H,h20,xB⟩
 exact ee W a p w u v
lemma iW{L:mP}(bL:L _⦋0⦌)(g:ax⟶L)(o:g.app (op ⦋0⦌) .pt=bL):∃(e:Fin 7->L _⦋1⦌) (l:∀j,L.δ 1 (e j)=bL) (f:∀j,L.δ 0 (e j)=bL) (a:Fin 7->L _⦋2⦌) (d:∀k,L.δ 2 (a k)=e (az k).1) (b:∀k,L.δ 0 (a k)=e (az k).2.1) (c:∀k,L.δ 1 (a k)=e (az k).2.2),dk bL e l f a d b c=g:=by
 let e:Fin 7->L _⦋1⦌:=fun j=>g.app (op ⦋1⦌) (.ao j mv rfl rfl);let a:Fin 7->L _⦋2⦌:=fun k=>g.app (op ⦋2⦌) (.ap k mv rfl ⟨1,rfl⟩ rfl);have l:∀j,L.δ 1 (e j)=bL:=fun j=>(kL (g.naturality (lF 1).op).symm (.ao j mv rfl rfl)).trans o;have f:∀j,L.δ 0 (e j)=bL:=fun j=>(kL (g.naturality (lF 0).op).symm (.ao j mv rfl rfl)).trans o
 have d:∀k,L.δ 2 (a k)=e (az k).1:=fun k=>(kL (g.naturality (lF 2).op).symm _).trans (mR (g.app (op ⦋1⦌)) ((cZ (j7 (lF (2:Fin 3))) _).trans (by
  dsimp only[aJ];rw[zP (fun h=>by cases (show(1:Fin 3)=2 from h.2)),zO ⟨rfl,rfl⟩]
  congr 1;exact ka (fun i=>by fin_cases i<;>rfl))))
 have b:∀k,L.δ 0 (a k)=e (az k).2.1:=fun k=>(kL (g.naturality (lF 0).op).symm _).trans (mR (g.app (op ⦋1⦌)) ((cZ (j7 (lF (0:Fin 3))) _).trans (by
  dsimp only[aJ];rw[zP (fun h=>by cases (show(1:Fin 3)=0 from h.1)),zP (fun h=>by cases (show(1:Fin 3)=0 from h.1)),zO ⟨rfl,rfl⟩]
  congr 1;exact ka (fun i=>by fin_cases i<;>rfl))))
 have c:∀k,L.δ 1 (a k)=e (az k).2.2:=fun k=>(kL (g.naturality (lF 1).op).symm _).trans (mR (g.app (op ⦋1⦌)) ((cZ (j7 (lF (1:Fin 3))) _).trans (by
  dsimp only[aJ];rw[zO ⟨rfl,rfl⟩,zP fun⟨i,p⟩=>l4 1 i p];congr 1;exact ka (fun i=>by fin_cases i<;>rfl))))
 refine⟨e,l,f,a,d,b,c,kc (fun⟨n⟩=>fun s=>?_)⟩
 induction n using lr with|_ m=>
 cases s with
 | pt=>exact(mR (L.map (k7 ⦋m⦌ ⦋0⦌ 0).op) o.symm).trans (kL (g.naturality (k7 ⦋m⦌ ⦋0⦌ 0).op).symm .pt)
 | ao j α a0 a1=>
  refine(kL (g.naturality (zD (k3 α:⦋m⦌⟶⦋1⦌))).symm
  (.ao j mv rfl rfl)).trans (mR (g.app (op ⦋m⦌)) ?_)
  refine(cZ α _).trans ?_;dsimp only[aJ];rw[zO ⟨a0,a1⟩];rfl
 | ap k α a0 a1 a2=>
  refine(kL (g.naturality (zD (k3 α:⦋m⦌⟶⦋2⦌))).symm
  (.ap k mv rfl ⟨1,rfl⟩ rfl)).trans (mR (g.app (op ⦋m⦌)) ?_)
  refine(cZ α _).trans ?_;dsimp only[aJ];rw[zO ⟨a0,a2⟩,zO (show ∃i,(OrderHom.id.comp α) i=1 from a1)];rfl
lemma fg(W:mP)[W.KanComplex](c:W _⦋0⦌)(g:ax⟶aM W c)(M:g.app (op ⦋0⦌) .pt=aP W c):∃(C:ax⟶aM W c) (w7 wH:ax⊗Δ[1]⟶aM W c),ι₀≫w7=g∧ι₁≫w7=C∧ι₀≫wH=C∧ι₁≫wH=mF (aP W c):=by
 let L:mP:=aM W c;let l:L _⦋0⦌:=aP W c;let b1:L _⦋1⦌:=L.σ 0 l;obtain⟨e,w,v,E,t,p,r,G⟩:=iW l g M;let x:Fin 7->dT (aM W c) (aP W c):=fun j=>zC (aL L l) ⟨e j,w j,v j⟩;have d:∀k:Fin 7,x (az k).1*x (az k).2.1=x (az k).2.2:=fun k=>e5 (K:=L) (b:=l) ⟨E k,t k,p k,r k⟩;have h:x 2=x 0*x 0:=(d 0).symm;have m:x 3=x 2*x 2:=(d 1).symm;have z:x 4=x 1*x 1:=(d 2).symm;have B:x 5=x 0*x 1:=(d 3).symm;have n:x 6=x 3*x 0:=(d 4).symm;have H:x 4*x 1=x 6:=d 5;have I:x 5*x 5=x 6:=d 6;have J:(x 0*x 0)*(x 1*x 1)=(x 0*x 0)*(x 0*x 0*x 0):=by
  calc (x 0*x 0)*(x 1*x 1)=(x 0*x 1)*(x 0*x 1):=by simp only[y2];exact mR (x 0*·) (kk (y2 (x 0) (x 1) (x 1)) ((mR (·*x 1) ((fx W c).mul_comm (x 0) (x 1))).trans (y2 (x 1) (x 0) (x 1))))
   _=x 6:=by rw[<-B,I]
   _=(x 0*x 0)*(x 0*x 0*x 0):=by rw[n,m,h];simp only[y2]
 have u:x 1*x 1=x 0*x 0*x 0:=mul_left_cancel J
 have D:x 1=x 0*x 0:=mul_left_cancel (a:=x 0*x 0*x 0) (by
  calc (x 0*x 0*x 0)*x 1=x 6:=by rw[<-u,<-z,H]
   _=(x 0*x 0*x 0)*(x 0*x 0):=by rw[n,m,h];simp only[y2])
 have f:x 0=1:=mul_left_cancel (a:=x 0*x 0*x 0) (by
  calc (x 0*x 0*x 0)*x 0=x 1*x 1:=by rw[D];simp only[y2]
   _=(x 0*x 0*x 0)*1:=by rw[u,y1])
 have o:x 1=1:=by rw[D,f,y1]
 have N:∀j:Fin 7,x j=1:=fun j=>by
  fin_cases j
  exacts[f,o,by change x 2=1;rw[h,f,y1],by change x 3=1;rw[m,h,f,y1,y1],by change x 4=1;rw[z,o,y1],by change x 5=1;rw[B,f,o,y1],by change x 6=1;rw[n,m,h,f,y1,y1,y1]]
 have F:∀j:Fin 7,∃a:L _⦋2⦌,L.δ 2 a=e j∧L.δ 0 a=b1∧L.δ 1 a=b1:=fun j=>Quotient.exact (s:=aL L l) (N j)
 choose A hA using F;have O:∀{q:ℕ} (i j:Fin (q+2)) (y:i≤j) (s:L _⦋q+2⦌),L.δ i (L.δ j.succ s)=L.δ j (L.δ i.castSucc s):=fun i j y s=>kL (kO (X:=L) y) s;exact em W c g e w v E t p r G A hA
def dI(n k:ℕ)(_:k≤n):⦋n⦌⟶⦋n-k+1⦌:=k3
 ⟨fun i=>if hi:i.1<k then 0 else ⟨i.1-k+1,Nat.succ_lt_succ (lN (lg (lO i.2) k))⟩,fun i j a=>by
  have h:i.1≤j.1:=a;have:=i.2;have:=j.2;dsimp only;split_ifs<;>simp only[Fin.le_iff_val_le_val,Fin.val_zero]<;>omega⟩
def bG(n k:ℕ)(a:k≤n):Fin (n-k+1) →o Fin (n+1):=⟨fun j=>⟨j.1+k,by omega⟩,fun _ _ h=>by simp only[Fin.le_iff_val_le_val];have:_≤_:=h;omega⟩
lemma dg{X:mP}{n:ℕ}(s:bF X n):let k:=(lz fun i:Fin (n+1)=>s.al i=true).card
 ∀i:Fin (n+1),s.al i=true↔i.1<k:=fun i=>by
 let S:=lz fun j:Fin (n+1)=>s.al j=true;refine⟨fun g=>?_,fun e=>?_⟩
 · have a:Finset.Iic i⊆S:=fun j b=>la ⟨l9 _,s.an j i (Finset.mem_Iic.mp b) g⟩
   have c:=card_le_card a;rw[Fin.card_Iic] at c;exact Nat.lt_of_succ_le c
 · by_contra f
   have a:S⊆Finset.Iio i:=fun j b=>Finset.mem_Iio.mpr (lt_of_not_ge fun d=>f (s.an i j d (lm b).2));exact Nat.not_le.mpr e ((card_le_card a).trans (by rw[Fin.card_Iio]))
def bg{X:mP}{r:ℕ}(x:X _⦋r⦌):bF X (r+1) where
 al i:=match i.1 with|0=>true|_+1=>false
 an i j yR hj:=by
  have:i.1≤j.1:=yR;cases i with|mk iv hi=>cases j with|mk jv hj'=>cases jv with
   | zero=>cases eq_zero_of_le_zero this;rfl
   | succ _=>cases hj
 ah m φ xE:=X.map (zD (k3
  ⟨fun a=>⟨(φ a).1-1,by
   have b:=xE a;cases e:φ a using Fin.cases with
   | zero=>exact mG (by rw[e] at b;exact l3 b)
   | succ j=>exact j.2⟩,fun c d h=>by
    have:(φ c).1≤(φ d).1:=φ.monotone h;simp only[Fin.le_iff_val_le_val];omega⟩:⦋m⦌⟶⦋r⦌)) x
 am w8 xV ψ φ xE:=by
  let u:⦋xV⦌⟶⦋r⦌:=k3 ⟨fun a=>⟨(φ a).1-1,by
   have b:=xE a;cases e:φ a using Fin.cases with
   | zero=>exact mG (by rw[e] at b;exact l3 b)
   | succ j=>exact j.2⟩,fun c d h=>by
    have:(φ c).1≤(φ d).1:=φ.monotone h;simp only[Fin.le_iff_val_le_val];omega⟩
  exact(mR (fun f:⦋w8⦌⟶⦋r⦌=>X.map f.op x) (kb (fun _=>rfl))).trans (kL (X.map_comp u.op ψ.op) x)
def cD{X W:mP}(w:W _⦋0⦌)(H:X⊗Δ[1]⟶aM W w):aK X⊗Δ[1]⟶W:=((kV (aI X) (lp X)).map
  (z7 Δ[1])).desc
  {app:=fun⟨n⟩=>ml fun p:bF X n.len×_=>let k:=(lz fun i:Fin (n.len+1)=>p.1.al i=true).card
    if hk:0<k∧k≤n.len then
     let A:=bG n.len k hk.2
     W.map (dI n.len k hk.2).op (H.app (op ⦋n.len-k⦌)
      (p.1.ah (n.len-k) A (fun a=>k9 fun z=>by
       have:=(dg p.1 _).mp z;change a.1+_<_ at this;omega),Δ[1].map (op (k3 A:⦋n.len-k⦌⟶n)) p.2)).val
    else W.map (k7 n ⦋0⦌ 0).op w
   naturality:=fun⟨wB⟩ ⟨wC⟩ θop=>kQ _ _ fun⟨s,b⟩=>by
    let l:=θop.unop;induction wB using lr with|_ g=>
    induction wC using lr with|_ xV=>
    let y:bF X xV:=(bU X).map l.op s;let d:=(lz fun i:Fin (g+1)=>s.al i=true).card;let xY:=(lz fun i:Fin (xV+1)=>y.al i=true).card;have r:∀j,(j7 l j).1<d↔j.1<xY:=fun j=>(dg s (j7 l j)).symm.trans (dg y j);have E:d≤g+1∧xY≤xV+1:=⟨(card_le_univ _).trans (by simp),(card_le_univ _).trans (by simp)⟩
    change(if t:0<xY∧xY≤xV then _ else _)=W.map l.op (if q:0<d∧d≤g then _ else _);by_cases q:0<d∧d≤g
    · rw[zO q]
      have hsg:∀a,s.al ((bG g d q.2) a)=false:=fun a=>k9 fun z=>by have:=(dg s _).mp z;change a.1+d<d at this;omega
      let w0:(X⊗Δ[1]) _⦋g-d⦌:=(s.ah (g-d) (bG g d q.2) hsg,Δ[1].map (k3 (bG g d q.2):⦋g-d⦌⟶⦋g⦌).op b)
      let v:=H.app (op ⦋g-d⦌) w0
      by_cases t:0<xY∧xY≤xV
      · rw[zO t]
        let o:⦋xV-xY⦌⟶⦋g-d⦌:=k3 ⟨fun a=>have ha:a.1+xY<xV+1:=by have:a.1<xV-xY+1:=a.2;have:xY≤xV:=t.2;omega
         ⟨(j7 l ⟨a.1+xY,ha⟩).1-d,by have:_<g+1:=(j7 l ⟨a.1+xY,ha⟩).2;have:d≤g:=q.2;omega⟩,fun _ _ h=>lg ((j8 l) (ln h xY)) d⟩
        have B:(j9 l) (bG xV xY t.2)=(bG g d q.2).comp (j7 o):=ka (fun a=>mT (lA (Nat.not_lt.mp fun c=>by have:=(r ((bG xV xY t.2) a)).mp c;change a.1+xY<xY at this;omega)).symm)
        have hsy:∀a,y.al ((bG xV xY t.2) a)=false:=fun a=>k9 fun z=>by have:=(dg y _).mp z;change a.1+xY<xY at this;omega
        have D:((y.ah (xV-xY) (bG xV xY t.2) hsy,Δ[1].map (k3 (bG xV xY t.2):⦋xV-xY⦌⟶⦋xV⦌).op (Δ[1].map l.op b)):(X⊗Δ[1]) _⦋xV-xY⦌)=(X⊗Δ[1]).map o.op w0:=mQ (((show ∀(p q:Fin (xV-xY+1) →o Fin (g+1)),p=q->∀h1 h2,s.ah (xV-xY) p h1=s.ah (xV-xY) q h2 by rintro _ _ rfl _ _;rfl) _ _ B _ _).trans (s.am (xV-xY) (g-d) o (bG g d q.2) hsg))
         ((kL (Δ[1].map_comp l.op (k3 (bG xV xY t.2):⦋xV-xY⦌⟶⦋xV⦌).op).symm b).trans ((mR (fun f:⦋xV-xY⦌⟶⦋g⦌=>Δ[1].map f.op b) (kb (f:=k3 (bG xV xY t.2)≫l) (g:=o≫k3 (bG g d q.2)) fun a=>DFunLike.congr_fun B a)).trans (kL (Δ[1].map_comp (k3 (bG g d q.2):⦋g-d⦌⟶⦋g⦌).op o.op) b)))
        refine(mR (fun z=>W.map (dI xV xY t.2).op (H.app (op ⦋xV-xY⦌) z).val) D).trans ((mR (W.map (dI xV xY t.2).op) (show(H.app (op ⦋xV-xY⦌) ((X⊗Δ[1]).map o.op w0)).val=W.map (mt o).op v.val from mR aA.val (kL (H.naturality o.op) w0))).trans ((kL (W.map_comp (mt o).op (dI xV xY t.2).op).symm v.val).trans ((mR (fun f:⦋xV⦌⟶⦋g-d+1⦌=>W.map f.op v.val) (kb (f:=dI xV xY t.2≫mt o) (g:=l≫dI g d q.2) fun j=>mT ?_)).trans (kL (W.map_comp (dI g d q.2).op l.op) v.val))))
        change(Fin.cases (motive:=fun _=>Fin (g-d+2)) 0 (fun u=>(j7 o u).succ) (if h:j.1<xY then 0 else Fin.succ ⟨j.1-xY,lN (lg (lO j.2) xY)⟩)).1=(if h:(j7 l j).1<d then (0:Fin (g-d+2)) else ⟨(j7 l j).1-d+1,_⟩).1
        by_cases x:j.1<xY
        · rw[zO x,zO ((r j).mpr x)];rfl
        · rw[zP x,zP fun c=>x ((r j).mp c)];exact mR (fun u=>(j7 l u).1-d+1) (mT (lA (Nat.not_lt.mp x)))
      · rw[zP t,<-z3,<-W.map_comp,<-op_comp]
        rcases(show xY=0∨xY=xV+1 by omega) with C|yI
        · let o:⦋xV⦌⟶⦋g-d⦌:=k3 ⟨fun j=>⟨(j7 l j).1-d,by have:_<g+1:=(j7 l j).2;have:=q.2;omega⟩,fun _ _ h=>lg ((j8 l) h) d⟩
          rw[show l≫dI g d q.2=o≫lF 0 from kb (fun j=>mT (by
           change(if h:_ then (0:Fin _) else ⟨_,_⟩).1=_;rw[zP (show ¬(j7 l j).1<d by rw[r,C];omega)];rfl)),op_comp,W.map_comp,z3];exact((mR (W.map o.op) v.d0).trans (by rw[<-z3,<-W.map_comp];exact mR (fun f:⦋xV⦌⟶⦋0⦌=>W.map f.op w) (lL _ _))).symm
        · rw[show l≫dI g d q.2=k7 ⦋xV⦌ ⦋0⦌ 0≫k7 ⦋0⦌ _ 0 from kb (fun j=>by
           change(if h:_ then (0:Fin _) else _)=0;exact zO ((r j).mpr (by have:j.1<xV+1:=j.2;omega))),op_comp,W.map_comp,z3];exact(mR (W.map (k7 ⦋xV⦌ ⦋0⦌ 0).op) v.v0).symm
    · rw[zP q,zP (show ¬(0<xY∧xY≤xV) from fun⟨a,b⟩=>(show d=0∨d=g+1 by omega).elim (fun e=>not_lt_zero _ (e▸(r 0).mpr a))
      fun e=>by have:xV<xY:=(r (last xV)).mp (by rw[e];exact(j7 l (last xV)).2);omega), <-z3,<-W.map_comp];exact mR (fun f:⦋xV⦌⟶⦋0⦌=>W.map f.op w) (lL _ _)}
  (mF w) (kc (fun⟨n⟩=>fun _=>by
   induction n using lr with|_ m=>exact zP fun h=>by obtain⟨i,hi⟩:=Finset.card_pos.mp h.1;cases (lm hi).2))
def cP{X W:mP}(a:W _⦋0⦌)(g:X⟶aM W a):aK X⟶W:=ι₀≫cD a (kC X Δ[1]≫g)
lemma b6{X Y Z:mP}(f:X⟶Y)(g:Y⊗Δ[1]⟶Z):f≫ι₀≫g=ι₀≫(f▷Δ[1])≫g:=kk (ma f ι₀ g) ((mR (·≫g) (ι₀_comp f)).trans (ma _ _ g))
lemma dJ{X Y Z:mP}(f:X⟶Y)(g:Y⊗Δ[1]⟶Z):f≫ι₁≫g=ι₁≫(f▷Δ[1])≫g:=kk (ma f ι₁ g) ((mR (·≫g) (ι₁_comp f)).trans (ma _ _ g))
def eh(Y:mP):Y⊗Δ[0]≅Y:=whiskerLeftIso Y
 (isTerminalTensorUnit.uniqueUpToIso
  isTerminalObj₀).symm≪≫ρ_ Y
lemma iF(Y:mP):(Y◁stdSimplex.δ (1:Fin 2))=(eh Y).hom≫ι₀:=kt _ _ rfl
  (kc (fun k z=>lu
   (kb (fun i=>by
    have a:(j7 (mN ((kD Y Δ[0]).app k z))) i=0:=eq_zero _;exact mR (succAbove (1:Fin 2)) a))))
lemma iJ(Y:mP):(Y◁stdSimplex.δ (0:Fin 2))=(eh Y).hom≫ι₁:=kt _ _ rfl
  (kc (fun k z=>lu
   (kb (fun i=>by
    have a:(j7 (mN ((kD Y Δ[0]).app k z))) i=0:=eq_zero _;exact mR (succAbove (0:Fin 2)) a))))
lemma fv{X W:mP}(xW:W _⦋0⦌)(H:X⊗Δ[1]⟶aM W xW): ι₀≫cD xW H=cP xW (ι₀≫H)∧ι₁≫cD xW H=cP xW (ι₁≫H)∧(pushout.inr (aI X) (lp X)▷Δ[1])≫cD xW H=mF xW:=by
 let b:=pushout.inl (aI X) (lp X);let a:=pushout.inr (aI X) (lp X);have c:(a▷Δ[1])≫cD xW H=mF xW:=by dsimp only[a,cD];exact IsPushout.inr_desc _ _ _ _
 refine⟨z2 ?_ ?_,z2 ?_ ?_,c⟩
 · have e:mJ (aI X▷Δ[1]) (lp X▷Δ[1]) (b▷Δ[1]) (a▷Δ[1]):=(kV (aI X) (lp X)).map (z7 Δ[1]);refine(b6 b (cD xW H)).trans ((mR (ι₀≫·) (e.inl_desc _ _ _)).trans (zZ ?_ (mR (ι₀≫·) (e.inl_desc _ _ _)).symm));exact kc (fun⟨n⟩=>fun _=>by induction n using lr with|_ m=>rfl)
 · have e:mJ (aI X▷Δ[1]) (lp X▷Δ[1]) (b▷Δ[1]) (a▷Δ[1]):=(kV (aI X) (lp X)).map (z7 Δ[1]);exact((b6 a (cD xW H)).trans (mR (ι₀≫·) c)).trans ((b6 a (cD xW (kC X Δ[1]≫ι₀≫H))).trans (mR (ι₀≫·) (e.inr_desc _ _ _))).symm
 · have e:mJ (aI X▷Δ[1]) (lp X▷Δ[1]) (b▷Δ[1]) (a▷Δ[1]):=(kV (aI X) (lp X)).map (z7 Δ[1]);refine(dJ b (cD xW H)).trans ((mR (ι₁≫·) (e.inl_desc _ _ _)).trans (zZ ?_ (mR (ι₀≫·) (e.inl_desc _ _ _)).symm));exact kc (fun⟨n⟩=>fun _=>by induction n using lr with|_ m=>rfl)
 · have e:mJ (aI X▷Δ[1]) (lp X▷Δ[1]) (b▷Δ[1]) (a▷Δ[1]):=(kV (aI X) (lp X)).map (z7 Δ[1]);exact(((dJ a (cD xW H)).trans (mR (ι₁≫·) c)).trans (kc (fun⟨k⟩ _=>mR (fun f:k⟶⦋0⦌=>W.map f.op xW) (lL _ _)):ι₁≫mF xW=ι₀≫mF xW)).trans ((b6 a (cD xW (kC X Δ[1]≫ι₁≫H))).trans (mR (ι₀≫·) (e.inr_desc _ _ _))).symm
def iM{X W:mP}(e:W _⦋0⦌)(f:aK X⟶W)(q:f.app (op ⦋0⦌) ((pushout.inl (aI X) (lp X)).app (op ⦋0⦌) (bp X))=e)(r:pushout.inr (aI X) (lp X)≫f=mF e):X⟶aM W e where
 app:=fun⟨n⟩=>ml fun x=>let b:bU X⟶W:=pushout.inl (aI X) (lp X)≫f
  (⟨b.app (op ⦋n.len+1⦌) (bg x),(kL
   (b.naturality (k7 ⦋0⦌ ⦋n.len+1⦌ 0).op).symm (bg x)).trans ((mR (b.app (op ⦋0⦌))
    (show(bU X).map (k7 ⦋0⦌ ⦋n.len+1⦌ 0).op (bg x)=bp X from aN (y0 fun _=>rfl)
      fun _ _ h _=>mG (by cases (show true=false from h 0)))).trans (show b.app (op ⦋0⦌) (bp X)=e from q)),(kL
    (b.naturality (lF 0).op).symm (bg x)).trans ((mR (b.app (op ⦋n.len⦌))
     (show(bU X).map (lF 0).op (bg x)=(aI X).app (op ⦋n.len⦌) x from aN
       (y0 fun i=>by dsimp[bU,bg,aI,SimplexCategory.δ];rfl)
       fun m d _ _=>by
        dsimp[bU,bg,aI,SimplexCategory.δ];exact mR (fun u:⦋m⦌⟶⦋n.len⦌=>X.map u.op x) (kb (fun _=>mT rfl)))).trans ((kd ((condition_assoc f).trans (mR (lp X≫·) r)) (op ⦋n.len⦌)) x))⟩:aA W e n.len)
 naturality:=fun⟨wB⟩ ⟨wC⟩ θ=>kQ _ _ fun x=>bA (by
  induction wB using lr with|_ l=>
  induction wC using lr with|_ o=>
  let b:bU X⟶W:=pushout.inl (aI X) (lp X)≫f
  exact(mR (b.app (op ⦋o+1⦌)) (by
   refine aN (y0 fun i=>by cases i using Fin.cases<;>rfl) fun m d h _=>?_
   change X.map _ (X.map θ.unop.op x)=X.map _ x;rw[<-z3,<-X.map_comp,<-op_comp];refine mR (fun u:⦋m⦌⟶⦋l⦌=>X.map u.op x) (kb (fun a=>mT ?_))
   have g:=h a
   obtain⟨j,hfa⟩:∃j,d a=Fin.succ j:=by
    cases p:d a using Fin.cases with
    | zero=>rw[p] at g;cases g
    | succ j=>exact⟨j,rfl⟩
   change(θ.unop.toOrderHom ⟨(d a).1-1,_⟩).1=(Fin.cases (motive:=fun _=>Fin _) 0 (fun u=>(θ.unop.toOrderHom u).succ) (d a)).1-1
   have k:(⟨(d a).1-1,Nat.sub_lt_right_of_lt_add (lB fun c=>by rw[show d a=0 from mT c] at g;cases g) (d a).2⟩:Fin _)=j:=mT (show(d a).1-1=j.1 by rw[hfa];rfl)
   exact(mR (fun u=>(θ.unop.toOrderHom u).1) k).trans (by rw[hfa];rfl))).trans (kL (b.naturality (mt θ.unop).op) (bg x))
)
lemma hK{X W:mP}(g:W _⦋0⦌)(f:aK X⟶W)(A:f.app (op ⦋0⦌) ((pushout.inl (aI X) (lp X)).app (op ⦋0⦌) (bp X))=g)(t:pushout.inr (aI X) (lp X)≫f=mF g):cP g (iM g f A t)=f:=by
 let j:bU X⟶W:=pushout.inl (aI X) (lp X)≫f;dsimp only[cP,cD];refine z2 ?_ ((b6 _ _).trans ((mR (ι₀≫·) (IsPushout.inr_desc _ _ _ _)).trans t.symm))
 refine(b6 _ _).trans ((mR (ι₀≫·) (IsPushout.inl_desc _ _ _ _)).trans (kc fun⟨n⟩ s=>?_))
 induction n using lr with|_ m=>
 let k:=(lz fun i:Fin (m+1)=>s.al i=true).card;have e:∀i,s.al i=true↔i.1<k:=dg s;change(if d:0<k∧k≤m then _ else _)=j.app (op ⦋m⦌) s;by_cases d:0<k∧k≤m
 · rw[zO d];let x:=s.ah (m-k) (bG m k d.2) fun a=>k9 fun w=>by have:=(e _).mp w;change a.1+_<_ at this;omega
   dsimp only[iM];refine(kL (j.naturality (dI m k d.2).op).symm (bg x)).trans (mR (j.app (op ⦋m⦌)) ?_)
   have z:∀i:Fin (m+1),(((bU X).map (dI m k d.2).op) (bg x)).al i=s.al i:=fun i=>by
    change(match (if h:i.1<k then (0:Fin (m-k+2)) else ⟨i.1-k+1,Nat.add_lt_add_right (lN (lg (lO i.2) k)) 1⟩).1 with
     | 0=>true|_+1=>false)=s.al i
    by_cases l:i.1<k
    · rw[zO l];exact((e i).mpr l).symm
    · rw[zP l];exact(k9 fun c=>l ((e i).mp c)).symm
   refine aN (funext z) fun q φ p _=>?_
   have y:∀a,¬(φ a).1<k:=fun a c=>ly (kk (p a) ((z (φ a)).trans ((e (φ a)).mpr c)));let r:⦋q⦌⟶⦋m-k⦌:=k3 ⟨fun a=>⟨(φ a).1-k,lN (lg (lO (φ a).2) k)⟩,fun a b C=>lg (φ.monotone C) k⟩
   have B:=s.am q (m-k) r (bG m k d.2) (fun a=>k9 fun w=>by
    have:=(e _).mp w;change a.1+_<_ at this;omega)
   have E:(bG m k d.2).comp (j7 r)=φ:=ka (fun a=>mT (lA (Nat.not_lt.mp (y a))))
   refine(mR (fun u:⦋q⦌⟶⦋m-k⦌=>X.map u.op x) (kb (fun a=>mT (by
    change((if h:(φ a).1<k then (0:Fin (m-k+2))
     else ⟨(φ a).1-k+1,_⟩).1-1)=(φ a).1-k
    rw[zP (y a)];rfl)))).trans (kk B ?_)
   change s.ah q ((bG m k d.2).comp (j7 r)) _=s.ah q φ _;congr 1
 · rw[zP d];have D:k≤m+1:=(card_le_univ _).trans (by rw[Fintype.card_fin]);rcases(show k=0∨k=m+1 by omega) with F|yI
   · have o:∀i:Fin (m+1),s.al i=false:=fun i=>k9 fun c=>by
      have:=(e i).mp c;omega
     have v:s=(aI X).app (op ⦋m⦌) (s.ah m mv o):=aN (y0 fun i=>o i) fun q φ _ _=>s.am q m (k3 φ) mv o;rw[v];exact((kd ((condition_assoc f).trans (mR (lp X≫·) t)) (op ⦋m⦌)) _).symm
   · have v:s=(bU X).map (k7 ⦋m⦌ ⦋0⦌ 0).op (bp X):=aN (y0 fun i=>(e i).mpr (by rw[yI];exact i.2)) fun _ φ p _=>mG (ly (kk (p 0) ((e (φ 0)).mpr (by rw[yI];exact(φ 0).2))))
     rw[v];exact((kL (j.naturality (k7 ⦋m⦌ ⦋0⦌ 0).op) (bp X)).trans (mR (W.map (k7 ⦋m⦌ ⦋0⦌ 0).op) (show j.app (op ⦋0⦌) (bp X)=g from A))).symm
lemma g5{W:mP}[W.KanComplex]{xW:W _⦋0⦌}(y5:aK Δ[0]⟶aK ax)[Mono y5](m:Δ[0]⟶aK ax){f:aK ax⟶W}(h0:aK Δ[0]⊗Δ[1]⟶W)(j:ι₀≫h0=y5≫f)(s:ι₁≫h0=mF xW)(r:(pushout.inr (aI Δ[0]) (lp Δ[0])▷Δ[1])≫h0=mF xW)(w:pushout.inr (aI Δ[0]) (lp Δ[0])≫y5=m):∃(n:aK ax⟶W) (SH₀:aK ax⊗Δ[1]⟶W),ι₀≫SH₀=f∧ι₁≫SH₀=n∧(m▷Δ[1])≫SH₀=mF xW∧y5≫n=mF xW:=by
 let SP:mP:=aK ax;let S0:mP:=aK Δ[0];let c:=eh;let d:=iF;let a:=(ks (zF) y5 (stdSimplex.δ (1:Fin 2):Δ[0]⟶Δ[1]));have v:anodyneExtensions.{0} a.ι:=zK a gz
 let top:a.pt⟶W:=desc ((c SP).hom≫f) h0 (by
  change(y5▷Δ[0])≫(c SP).hom≫f=(S0◁stdSimplex.δ (1:Fin 2))≫h0;have u:(y5▷Δ[0])≫(c SP).hom=(c S0).hom≫y5:=rfl;rw[reassoc_of% u,d S0,z1,j])
 have:zB a.ι (lp W):=by
  have:zB (mO 0).ι ((pre a.ι).app W):=cQ v W 0;refine⟨fun{g _} _=>?_⟩
  have h:∀{k:SimplexCategory} (z:(mO 0).obj (op k)),False:=fun z=>z.2 fun b=>⟨0,mT (by omega)⟩
  let y:(mO 0:mP)⟶(ihom (SP⊗Δ[1])).obj W:=
   {app:=fun _=>ml fun z=>mG (h z)
    naturality:=fun _ _ _=>kQ _ _ fun z=>mG (h z)}
  have o:CommSq y (mO 0).ι ((pre a.ι).app W) (curry (kC a.pt Δ[0]≫g)):=⟨kc (fun _ z=>mG (h z))⟩;refine⟨⟨
   {l:=ι₀≫(kA (kC _ _)
     (lp _))≫uncurry o.lift
    fac_left:=?_
    fac_right:=kX _ _}⟩⟩
  have p:=mR uncurry o.fac_right;rw[uncurry_pre_app,mm] at p;refine kc (fun⟨k⟩=>fun x=>?_)
  exact(kd p (op k)) ((x,mj (k7 k ⦋0⦌ 0)):(a.pt⊗Δ[0]).obj (op k))
 let t:W⟶Δ[0]:=lp W;have e:CommSq top a.ι t (lp _):=⟨kX _ _⟩;let SH₀:SP⊗Δ[1]⟶W:=e.lift;have q:(SP◁stdSimplex.δ (1:Fin 2))≫SH₀=(c SP).hom≫f:=by
  have:=inl_desc ((c SP).hom≫f) h0 (show(y5▷Δ[0])≫(c SP).hom≫f=(S0◁stdSimplex.δ (1:Fin 2))≫h0 from by rw[<-z1,show(y5▷Δ[0])≫(c SP).hom=(c S0).hom≫y5 from rfl,ma,d S0,ma,j]);exact kk (a.inl_ι_assoc SH₀) ((mR (pushout.inl _ _≫·) e.fac_left).trans this)
 have i:(y5▷Δ[1])≫SH₀=h0:=kk (a.inr_ι_assoc SH₀) ((mR (pushout.inr _ _≫·) e.fac_left).trans (inr_desc _ _ _));refine⟨ι₁≫SH₀,SH₀,?_,rfl,?_,?_⟩
 · apply(cancel_epi (c SP).hom).mp;rw[<-z1,<-d SP,q]
 · rw[<-w];exact(mR (·≫SH₀) (comp_whiskerRight _ y5 Δ[1])).trans ((ma _ _ SH₀).trans ((mR _ i).trans r))
 · exact(dJ y5 SH₀).trans ((mR (ι₁≫·) i).trans s)
lemma jk{W:mP}(xW:W _⦋0⦌)(g:aK Δ[0]⟶W)(p:pushout.inr (aI Δ[0]) (lp Δ[0])≫g=mF xW):∃h0:aK Δ[0]⊗Δ[1]⟶W,ι₀≫h0=g∧ι₁≫h0=mF xW∧(pushout.inr (aI Δ[0]) (lp Δ[0])▷Δ[1])≫h0=mF xW:=by
 let S0:mP:=aK Δ[0];let a:bU Δ[0]⟶S0:=pushout.inl (aI Δ[0]) (lp Δ[0]);let h:Δ[0]⟶S0:=pushout.inr (aI Δ[0]) (lp Δ[0]);let yO:(Δ[0]:mP) _⦋0⦌:=mj (𝟙 ⦋0⦌);let d:W _⦋1⦌:=(a≫g).app (op ⦋1⦌) (bg yO);have o:W.δ 0 d=xW:=by
  refine(kL ((a≫g).naturality (lF 0).op).symm (bg yO)).trans ?_
  have y:(bU Δ[0]).map (lF 0).op (bg yO)=(aI Δ[0]).app (op ⦋0⦌) yO:=aN (y0 fun _=>rfl) fun _ _ _ _=>lu (lL _ _);have x:aI Δ[0]≫a≫g=mF xW:=(condition_assoc g).trans ((mR (lp Δ[0]≫·) p).trans rfl);exact(mR ((a≫g).app (op ⦋0⦌)) y).trans (((kd x (op ⦋0⦌)) yO).trans ((mR (fun u:⦋0⦌⟶⦋0⦌=>W.map u.op xW) (lL _ _)).trans (kL (W.map_id _) xW)))
 have e:mJ (aI Δ[0]▷Δ[1]) (lp Δ[0]▷Δ[1]) (a▷Δ[1]) (h▷Δ[1]):=(kV (aI Δ[0]) (lp Δ[0])).map (z7 Δ[1])
 let q {n:SimplexCategory} (s:(bU Δ[0]).obj (op n)) (b:(Δ[1]:mP).obj (op n)):n⟶⦋1⦌:=k3 ⟨fun i=>if s.al i=true∧(j7 (mN b)) i=0 then 0 else 1,fun i j k=>by
  dsimp only;split_ifs with l f f;exacts[z9,mx 1,mG (l ⟨s.an i j k f.1,mD (f.2▸(mN b).toOrderHom.monotone k) (mx _)⟩),z9]⟩
 let h0:S0⊗Δ[1]⟶W:=e.desc
  {app:=fun⟨_⟩=>ml fun⟨s,b⟩=>W.map (q s b).op d
   naturality:=fun⟨wB⟩ ⟨wC⟩ θ=>kQ _ _ fun⟨s,b⟩=>by
    induction wB using lr with|_ A=>induction wC using lr with|_ w=>
    exact(mR (fun u:⦋w⦌⟶⦋1⦌=>W.map u.op d) (kb (fun _=>rfl))).trans (kL (W.map_comp (q s b).op θ) d)}
    (mF xW)
    (kc (fun⟨n⟩=>fun⟨_,_⟩=>by
     induction n using lr with|_ m=>
     exact(mR (fun u:⦋m⦌⟶⦋1⦌=>W.map u.op d) (kb (fun _=>rfl))).trans ((kL (W.map_comp (lF (0:Fin 2)).op (k7 ⦋m⦌ ⦋0⦌ 0).op) d).trans (mR (W.map (k7 ⦋m⦌ ⦋0⦌ 0).op) (show W.map (lF 0).op d=xW from o)))))
 have t:ι₀≫h0=g:=z2 (by
  refine(ma a ι₀ h0).trans ((b6 a h0).trans ((mR (ι₀≫·) (e.inl_desc _ _ _)).trans ?_))
  refine kc (fun⟨n⟩=>fun s=>?_)
  induction n using lr with|_ m=>
  let r:⦋m⦌⟶⦋1⦌:=k3 ⟨fun i=>if s.al i=true then 0 else 1,fun i j k=>by dsimp only;split_ifs with l f f;exacts[z9,mx 1,mG (l (s.an i j k f)),z9]⟩
  have z:(bU Δ[0]).map r.op (bg yO)=s:=aN (y0 fun i=>by
   change(match (if s.al i=true then (0:Fin 2) else 1).1 with
    | 0=>true|_+1=>false)=s.al i
   cases s.al i<;>rfl)
   (fun _ _ _ _=>lu (lL _ _))
  exact(mR (fun u:⦋m⦌⟶⦋1⦌=>W.map u.op d) (kb (fun i=>by change(if s.al i=true∧(0:Fin 2)=0 then (0:Fin 2) else 1)=if s.al i=true then 0 else 1;simp))).trans ((kL ((a≫g).naturality r.op).symm
   (bg yO)).trans (mR ((a≫g).app (op ⦋m⦌)) z)))
  (by exact(ma h ι₀ h0).trans ((b6 h h0).trans ((mR (ι₀≫·) (e.inr_desc _ _ _)).trans p.symm)))
 have v:ι₁≫h0=mF xW:=z2 (by
  refine(ma a ι₁ h0).trans ((dJ a h0).trans ((mR (ι₁≫·) (e.inl_desc _ _ _)).trans ?_))
  refine kc (fun⟨n⟩=>fun s=>?_)
  induction n using lr with|_ m=>
  refine(mR (fun u:⦋m⦌⟶⦋1⦌=>W.map u.op d) (kb (fun i=>by change(if s.al i=true∧(1:Fin 2)=0 then (0:Fin 2) else 1)=1;exact zN fun c=>by cases c.2))).trans ((kL (W.map_comp (lF (0:Fin 2)).op
   (k7 ⦋m⦌ ⦋0⦌ 0).op) d).trans (mR (W.map (k7 ⦋m⦌ ⦋0⦌ 0).op)
    (show W.map (lF 0).op d=xW from o))))
  (by exact(ma h ι₁ h0).trans ((dJ h h0).trans (mR (ι₁≫·) (e.inr_desc _ _ _))))
 exact⟨h0,t,v,e.inr_desc _ _ _⟩
lemma c7:lb (aK ax):=by
 let P:=ax;let SP:=aK P;let c:bU P⟶SP:=pushout.inl _ _;let y6:Δ[0]⟶SP:=pushout.inr _ _;have:Mono y6:=⟨fun _ _ _=>kX _ _⟩;let i:Δ[0]⟶P:=mF .pt;let F:=lp P;let S0:=aK Δ[0];let E:bU Δ[0]⟶S0:=pushout.inl _ _;let K:Δ[0]⟶S0:=pushout.inr _ _
 let e:∀{A B:mP}(u:A⟶B),aK A⟶aK B:=fun u=>desc (bo.map u≫pushout.inl _ _) (pushout.inr _ _) (by
  exact(ma (aI _) (bo.map u) _).symm.trans ((mR (·≫_) (dG u)).trans ((ma u (aI _) _).trans ((mR (u≫·) z4).trans ((ma _ _ _).symm.trans (mR (·≫_) (kX _ _)))))))
 let y5:S0⟶SP:=e i;have yD:y5≫e F=𝟙 S0:=z2 ((inl_desc_assoc _ _ _ _).trans ((ma (bo.map i) _ _).trans ((mR (bo.map i≫·) (inl_desc _ _ _)).trans ((ma _ _ _).symm.trans ((mR (·≫E) ((bo.map_comp i F).symm.trans ((mR bo.map (kX _ (𝟙 Δ[0]))).trans (bo.map_id _)))).trans ((lU _).trans (lV _).symm)))))) ((inr_desc_assoc _ _ _ _).trans ((inr_desc _ _ _).trans (lV _).symm));have:Mono y5:=mono_of_mono_fac yD;refine(aR (bI y6 fun Z _ n=>⟨fun{u v} sq=>⟨⟨?_⟩⟩⟩)).mp c5
 suffices hex:∃w:Δ[n]⟶(ihom SP).obj Z,(mO n).ι≫w=u∧w≫(pre y6).app Z=v from {l:=hex.choose,fac_left:=hex.choose_spec.1,fac_right:=hex.choose_spec.2}
 let b:∀{A B:mP},(A⟶(ihom B).obj Z)≃(B⟶(ihom A).obj Z):={toFun:=fun w=>curry ((β_ _ _).hom≫uncurry w),invFun:=fun w=>curry ((β_ _ _).hom≫uncurry w),left_inv:=fun _=>aT (by simp),right_inv:=fun _=>aT (by simp)};let W:=(ihom (mO n:mP)).obj Z;have:W.KanComplex:=cu _ Z;let y8:(ihom (Δ[n]:mP)).obj Z⟶W:=(pre (mO n).ι).app Z;let v0:=lR (b v);let xW:W _⦋0⦌:=y8.app _ v0;have H:∀{Y:mP},(mF v0:Y⟶_)≫y8=mF xW:=kc (fun⟨k⟩=>fun _=>(kL (y8.naturality (k7 k ⦋0⦌ 0).op) v0).symm);have G:∀{Y:mP}(y:Y _⦋0⦌),(mF y:Δ[0]⟶Y)=k6 y:=fun{Y} y=>kK ((mR (fun f:⦋0⦌⟶⦋0⦌=>Y.map f.op y) (lL _ _)).trans ((kL (Y.map_id _) y).trans (k4 _ _).symm))
 have p:∀{o a:SP⟶W}(SH:SP⊗Δ[1]⟶W),ι₀≫SH=o->ι₁≫SH=a->(y6▷Δ[1])≫SH=mF xW->(∃wG,wG≫y8=a∧y6≫wG=mF v0)->∃j,j≫y8=o∧y6≫j=mF v0:=by
  intro o a SH t h1 hrel ⟨wG,yN,yE⟩;let d:=ks (zF) y6 (stdSimplex.δ (0:Fin 2));let I:=ks (zF) (mO n).ι d.ι;let U:=ofIsTerminal internalHom (mO n).ι (terminal.from Z) terminalIsTerminal;have:zB d.ι y8:=(internalHomAdjunction₂.hasLiftingProperty_iff I U).mp (zK I (zK d jy) _ ((fibration_iff _).mp inferInstance));have q:CommSq (desc ((eh SP).hom≫wG) (mF v0) (by change((eh Δ[0]).hom≫y6)≫wG=_;rw[z1,yE];rfl)) d.ι y8 SH:=⟨z2 (by rw[inl_desc_assoc,z1 ((eh SP).hom),yN];refine zZ ?_ (d.inl_ι_assoc SH).symm;exact(mR ((eh SP).hom≫·) h1.symm).trans ((ma ((eh SP).hom) ι₁ SH).symm.trans (mR (·≫SH) (iJ SP).symm)))
   (by rw[inr_desc_assoc,H];exact hrel.symm.trans (d.inr_ι_assoc SH).symm)⟩
  exact(this.1 q).exists_lift.elim fun l=>⟨ι₀≫l.l,(ma ι₀ l.l y8).trans ((mR (ι₀≫·) l.fac_right).trans t),(b6 y6 l.l).trans ((mR (ι₀≫·) (((d.inr_ι_assoc l.l).symm.trans (mR (d.inr≫·) l.fac_left)).trans (inr_desc _ _ _))).trans (kc (fun⟨k⟩ _=>mR (fun f:k⟶⦋0⦌=>((ihom (Δ[n]:mP)).obj Z).map f.op v0) (lL _ _))))⟩
 have N:y6≫b u=mF xW:=by
  rw[G xW,show k6 xW=b v≫y8 from kK ((k4 _ _).trans (k5 _ _).symm)];refine aT ?_;dsimp[b,y8]
  rw[lj,mm,braiding_naturality_right_assoc,<-uncurry_pre_app,sq.w,uncurry_pre_app,lj,mm,<-BraidedCategory.braiding_naturality_left_assoc]
 obtain⟨t,V,X,ar⟩:=jk xW (y5≫b u) ((inr_desc_assoc _ _ _ _).trans N);obtain⟨a,SH₀,b0,b1,bs,r⟩:=g5 y5 y6 t V X ar (inr_desc _ _ _);have C:a.app _ (c.app _ (bp P))=xW:=by
  have ha:(E≫y5).app _ (bp Δ[0])=c.app _ (bp P):=by{exact(kd (inl_desc (f:=aI Δ[0]) (g:=lp Δ[0]) (bo.map i≫c) y6 _) (op ⦋0⦌) (bp Δ[0])).trans (mR (c.app (op ⦋0⦌)) (aN rfl fun _ _ h _=>by cases (show true=false from h 0)))}
  rw[<-ha];exact((kd (E≫=r) _) _).trans ((mR (fun f:⦋0⦌⟶⦋0⦌=>W.map f.op xW) (lL _ _)).trans (kL (W.map_id _) xW))
 have D:y6≫a=mF xW:=by rw[show y6=K≫y5 from (inr_desc _ _ _).symm,z1,r];rfl
 let M:=iM xW a C D
 obtain⟨ai,w7,wH,O,Q,R,S⟩:=fg W xW M (bA (by
  have T:(bo.map i).app (op ⦋1⦌) (bg (mj (𝟙 ⦋0⦌)))=bg (.pt:P _⦋0⦌):=aN rfl fun _ _ _ _=>rfl
  show(c≫a).app (op ⦋1⦌) (bg (.pt:P _⦋0⦌))=_;rw[<-T]
  exact(kd ((mR (·≫a) (inl_desc (f:=aI Δ[0]) (g:=lp Δ[0]) (bo.map i≫c) y6 _).symm).trans ((ma E y5 a).trans (mR (E≫·) r))) (op ⦋1⦌) (bg (mj (𝟙 ⦋0⦌)))).trans (mR (fun f:⦋1⦌⟶⦋0⦌=>W.map f.op xW) (lL _ _))))
 have hc:cP xW (mF (aP W xW):P⟶_)=mF xW:=z2 (by
  dsimp only[cP,cD];refine(b6 c _).trans ((mR (ι₀≫·) (IsPushout.inl_desc _ _ _ _)).trans (kc fun⟨k⟩ s=>?_));induction k using lr with|_ m=>
  change(if hk:_ then _ else _)=_;split_ifs with hk
  · change W.map _ (W.map (mt _).op (aP W xW).val)=_;rw[show(aP W xW).val=W.map (k7 ⦋1⦌ ⦋0⦌ 0).op xW from mR (fun f:⦋1⦌⟶⦋0⦌=>W.map f.op xW) (lL _ _)];simp only[<-z3,<-W.map_comp,<-op_comp];exact mR (fun f:⦋m⦌⟶⦋0⦌=>W.map f.op xW) (lL _ _)
  · rfl)
  ((b6 _ _).trans ((mR (ι₀≫·) (fv xW _).2.2).trans rfl))
 have x:=fv xW w7;have z:=fv xW wH;obtain⟨j,L,J⟩:=p SH₀ b0 b1 bs (p (cD xW w7) (x.1.trans ((mR (cP xW) O).trans (hK xW a C D))) (x.2.1.trans (by rw[Q])) x.2.2
  (p (cD xW wH) (z.1.trans (by rw[R])) (z.2.1.trans (by rw[S])) z.2.2 ⟨mF v0,H.trans hc.symm,rfl⟩))
 refine⟨b.symm j,b.injective (aT ?_),b.injective (aT ?_)⟩
 · rw[<-L];dsimp[b,y8];rw[mm,lj,mm,uncurry_pre_app,<-BraidedCategory.braiding_naturality_left_assoc,ku]
 · dsimp[b];rw[mm,uncurry_pre_app,mm,<-braiding_naturality_right_assoc,ku,<-lj,J,G v0,Equiv.symm_apply_apply];rfl
lemma jF:¬(∀(C:mP),C.Quasicategory->IsSifted C->ls C->AdmitsFinalIdempotent C):=by
 intro h;let X:=ax;let K:=fo X;let f:=f9 X;have a:=f8 X;have d:=dA a;let j:(aC X:mP)⟶aq K:=ay.map f≫(aC K).ι;have o:a6 j:=d5 (e8 a) (dX (ei K));have e:ls (aq K):=(d7 fun Q m=>@And.right _ _ o Q m).mp (@fS _ (fp ax));have:Mono f:=fQ a;have g:IsSifted (aq K):=eO K ((aR (dM d)).mp c7);let BG:mP:=zT (mK (mE (Fin 5)));have:BG.KanComplex:=eC;have:zB f (terminal.from BG):=a _ ((fibration_iff _).mp inferInstance);let b:CommSq eY f (terminal.from BG) (terminal.from K):=⟨lW _ _⟩
 exact g7 b.lift (f.app (op ⦋0⦌) .pt) (fun c n=>g4 (by
  have l:=aS f n;have i:f≫lp K≫c=mF (ll (mf _)):=kc (fun⟨k⟩=>fun _=>(mR (c.app (op k)) (lu (lL _ _))).trans ((kL (c.naturality (k7 k ⦋0⦌ 0).op) (mj (𝟙 ⦋0⦌))).trans (mR (BG.map (k7 k ⦋0⦌ 0).op) (ext₀ rfl))));rwa[b.fac_left,i] at l))
  (h _ (@eG K inferInstance) g e)
end M
end
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429437.main) := M.jF
