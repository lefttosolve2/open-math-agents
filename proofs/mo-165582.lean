import OMAStatements.S_mo_165582
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.LaurentSeries

section
universe u
open OMA.S_mo_165582

private noncomputable def singleComplex (A : Type u) [CommRing A]
    (N : Type u) [AddCommGroup N] [Module A N] (k : ℤ) :
    CochainComplex (ModuleCat A) ℤ :=
  (HomologicalComplex.single (ModuleCat A) (ComplexShape.up ℤ) k).obj (ModuleCat.of A N)


private noncomputable def twoTermComplex {A : Type u} [CommRing A]
    {N0 N1 : Type u} [AddCommGroup N0] [Module A N0] [AddCommGroup N1] [Module A N1]
    (f : N0 →ₗ[A] N1) : CochainComplex (ModuleCat A) ℤ where
  X n :=
    if n = 0 then ModuleCat.of A N0
    else if n = 1 then ModuleCat.of A N1
    else ModuleCat.of A PUnit
  d i j :=
    if hi : i = 0 then
      if hj : j = 1 then
        CategoryTheory.CategoryStruct.comp
          (CategoryTheory.eqToHom (if_pos hi))
          (CategoryTheory.CategoryStruct.comp (ModuleCat.ofHom f)
            (CategoryTheory.eqToHom
              ((if_neg (hj.symm ▸ one_ne_zero)).trans (if_pos hj)).symm))
      else 0
    else 0
  shape i j hij :=
    if hi : i = 0 then
      (dif_pos hi).trans
        (dif_neg fun hj : j = 1 =>
          hij ((congrArg (· + 1) hi).trans ((zero_add 1).trans hj.symm)))
    else dif_neg hi
  d_comp_d' i j _ _ _ :=
    if hi : i = 0 then
      if hj : j = 1 then
        (congrArg₂ CategoryTheory.CategoryStruct.comp rfl (dif_neg (hj.symm ▸ one_ne_zero))).trans
          CategoryTheory.Limits.comp_zero
      else
        (congrArg₂ CategoryTheory.CategoryStruct.comp
          ((dif_pos hi).trans (dif_neg hj)) rfl).trans
          CategoryTheory.Limits.zero_comp
    else
      (congrArg₂ CategoryTheory.CategoryStruct.comp (dif_neg hi) rfl).trans
        CategoryTheory.Limits.zero_comp

private noncomputable def fracToModSelf (A : Type u) [CommRing A] [IsDomain A] :
    FractionRing A →ₗ[A]
      (FractionRing A ⧸ LinearMap.range (Algebra.linearMap A (FractionRing A))) :=
  Submodule.mkQ (LinearMap.range (Algebra.linearMap A (FractionRing A)))

private noncomputable def dedekindInjRes (A : Type u) [CommRing A] [IsDomain A] :
    CochainComplex (ModuleCat A) ℤ :=
  twoTermComplex (fracToModSelf A)

private noncomputable def fracToCompletedRingHom
    (A : Type u) [CommRing A] [IsLocalRing A] [IsDomain A] :
    FractionRing A →+*
      Localization
        (Algebra.algebraMapSubmonoid (AdicCompletion (IsLocalRing.maximalIdeal A) A)
          (nonZeroDivisors A)) :=
  IsLocalization.lift (M := nonZeroDivisors A) (S := FractionRing A)
    (g := (algebraMap (AdicCompletion (IsLocalRing.maximalIdeal A) A)
      (Localization
        (Algebra.algebraMapSubmonoid (AdicCompletion (IsLocalRing.maximalIdeal A) A)
          (nonZeroDivisors A)))).comp
      (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)))
    (fun y =>
      IsLocalization.map_units
        (Localization
          (Algebra.algebraMapSubmonoid (AdicCompletion (IsLocalRing.maximalIdeal A) A)
            (nonZeroDivisors A)))
        (⟨algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A) y.1, y.1, y.2, rfl⟩ :
          Algebra.algebraMapSubmonoid (AdicCompletion (IsLocalRing.maximalIdeal A) A)
            (nonZeroDivisors A)))

private noncomputable def completionDegree (A : Type u) [CommRing A] [IsLocalRing A] [IsDomain A] :
    Cardinal.{u} :=
  @Module.rank (FractionRing A)
    (Localization
      (Algebra.algebraMapSubmonoid (AdicCompletion (IsLocalRing.maximalIdeal A) A)
        (nonZeroDivisors A)))
    _ _ (RingHom.toModule (fracToCompletedRingHom A))

section
open CategoryTheory Limits HomologicalComplex LinearMap Submodule Function Finset
open ModuleCat IsLocalRing
variable {A : Type u} [CommRing A] {K L : CochainComplex (ModuleCat.{u} A) ℤ}
variable (W : CochainComplex (ModuleCat.{u} A) ℤ)
private lemma sA_h (a b : ℤ):a-b+b=a:=sub_add_cancel a b
private lemma sA_D (a b : ℤ):a+b-b=a:=add_sub_cancel_right a b
private lemma sA_y {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module A M]
 [Module A N] {f g : M →ₗ[A] N} (h : f = g) (x : M):f x=g x:=
 LinearMap.congr_fun h x
private def sA_s {M : Type u} [AddCommGroup M] [Module A M] {p : Submodule A M}
 (x : M):M⧸p:=Submodule.Quotient.mk x
private lemma sA_M {M : Type u} [AddCommGroup M] [Module A M] (p : Submodule A M):Surjective (sA_s
 (p:=p)):=Submodule.Quotient.mk_surjective p
private lemma sA_ac (I : Ideal A):Surjective (Ideal.Quotient.mk I):=Ideal.Quotient.mk_surjective
private lemma sA_W {M : Type u} [AddCommGroup M] [Module A M] (p : Submodule A M)
 {x : M}:Submodule.Quotient.mk (p:=p) x=0↔x∈p:=Submodule.Quotient.mk_eq_zero p
private lemma sA_aS {M : Type u} [AddCommGroup M] [Module A M] (p : Submodule A M)
 {x : M}:sA_s (p:=p) x=0↔x∈p:=Submodule.Quotient.mk_eq_zero p
private noncomputable def sA_N {M N : Type u} [AddCommGroup M] [AddCommGroup N]
 [Module A M] [Module A N] (f : M →ₗ[A] N) (h : Bijective f):M≃ₗ[A]N:=
 .ofBijective f h
private lemma sA_ab {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module A M]
 [Module A N] (f : M →ₗ[A] N):Injective f↔∀ a,f a=0→a=0:=
 injective_iff_map_eq_zero f
private lemma sA_z {X : ModuleCat.{u} A} (h : IsZero X) (x : X):x=0:=
 (ModuleCat.isZero_iff_subsingleton.mp h).elim x 0
private noncomputable def sA_f (A : Type u) [CommRing A] (M : Type u) [AddCommGroup M]
 [Module A M] (k : ℤ):CochainComplex (ModuleCat.{u} A) ℤ:=singleComplex A M k
private noncomputable def sA_b (K L : CochainComplex (ModuleCat.{u} A) ℤ):CochainComplex
 (ModuleCat.{u} A) ℤ:=rHomComplex K L
private def sA_a (n : ℤ):ℤ:=koszulSign n
private noncomputable def sA_F (I M : CochainComplex (ModuleCat.{u} A) ℤ):=bidualityMap I M
private def sA_ai (I : CochainComplex (ModuleCat.{u} A) ℤ):=IsBoundedInjectiveComplex I
private lemma sA_K {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module A M]
 [Module A N] {f g : M →ₗ[A] N} (h : ∀ x, f x = g x):f=g:=LinearMap.ext h
private lemma sA_A {c : Type u} {p : c → Prop} {a b : Subtype p} (h : a.1 = b.1) :a=b:=Subtype.ext h
private def sA_d (n):Submodule A (W.X n):=ker (W.d n (n+1)).hom
private lemma sA_V (i j k) (x : W.X i) :(W.d j k).hom ((W.d i j).hom x)=0:=
 sA_y (congrArg ModuleCat.Hom.hom (W.d_comp_d i j k)) x
private def sA_b3 (n) :W.X (n-1)→ₗ[A] sA_d W n:=
 (W.d (n-1) n).hom.codRestrict (sA_d W n) (fun x=>sA_V W (n-1) n (n+1) x)
private def sA_e (n) :Submodule A (sA_d W n):=range (sA_b3 W n)
private def sA_m (n) (z : W.X n) (a : (W.d n (n + 1)).hom z = 0):sA_d W n⧸sA_e W n:=sA_s ⟨z,a⟩
private lemma sA_o (n) (c : sA_d W n ⧸ sA_e W n):∃(z:W.X n) (a:(W.d n (n+1)).hom z=0),sA_m W n z
 a=c:=by
 obtain⟨⟨z,a⟩,rfl⟩:=sA_M _ c;exact⟨z,a,rfl⟩
private lemma sA_r (n) {z : W.X n} (b : (W.d n (n + 1)).hom z = 0):sA_m W n z b=0↔∃ y:W.X (n-1),(W.d
 (n-1) n).hom y=z:=by
 change sA_s (p:=sA_e W n) ⟨z,b⟩=0↔_;rw[sA_aS,sA_e,LinearMap.mem_range]
 exact⟨fun⟨y,a⟩=>⟨y,congrArg Subtype.val a⟩,fun⟨y,a⟩=>⟨y,sA_A a⟩⟩
private lemma sA_al (n) {b a : W.X n} (d : (W.d n (n + 1)).hom b = 0) (c : (W.d n (n + 1)).hom a =
 0):sA_m W n b d=sA_m W n a c ↔∃ y:W.X (n-1),(W.d (n-1) n).hom y=b-a:=by
 rw[←sub_eq_zero];exact sA_r W n (by rw[map_sub,d,c,sub_zero])
private lemma sA_p (a : K ⟶ L) (i j)
 (x : K.X i):(L.d i j).hom ((a.f i).hom x)=(a.f j).hom ((K.d i j).hom x):=
 sA_y (congrArg ModuleCat.Hom.hom (a.comm i j)) x
private lemma sA_ah {b a : K ⟶ L} (h : ∀ (n) (x : K.X n), (b.f n).hom x = (a.f n).hom x):b=a:=
 hom_ext _ _ fun n=>ModuleCat.hom_ext (sA_K (h n))
private def sA_bF (a : K ⟶ L) (n) :sA_d K n→ₗ[A] sA_d L n:=
 ((a.f n).hom.comp (sA_d K n).subtype).codRestrict (sA_d L n) (fun z=>by
  change(L.d n (n+1)).hom ((a.f n).hom z.1)=0;rw[sA_p,z.2,map_zero])
private noncomputable def sA_c (a : K ⟶ L) (n):(sA_d K n⧸sA_e K n)→ₗ[A](sA_d L n⧸sA_e L n):=
 mapQ (sA_e K n) (sA_e L n) (sA_bF a n) (by
  rintro _ ⟨y,rfl⟩;exact⟨(a.f (n-1)).hom y,sA_A (sA_p a (n-1) n y)⟩)
private lemma sA_I (a : K ⟶ L) (n) (z : K.X n) (b : (K.d n (n + 1)).hom z = 0):sA_c a n (sA_m K n z
 b) =sA_m L n ((a.f n).hom z) (by rw[sA_p,b,map_zero]):=rfl
private lemma sA_bc (n : ℤ) :sA_c (𝟙 W) n=LinearMap.id:=by ext ⟨_,_⟩;rfl
private lemma sA_U {M} (b : K ⟶ L) (a : L ⟶ M) (n) :sA_c (b≫a) n=(sA_c a n).comp (sA_c b n):=by
 ext ⟨_,_⟩;rfl
private noncomputable def sA_aR (n : ℤ) :(W.sc' (n-1) n (n+1)).LeftHomologyData where
 K:=of A (sA_d W n)
 H:=of A (sA_d W n⧸sA_e W n)
 i:=ofHom (sA_d W n).subtype
 π:=ofHom (sA_e W n).mkQ
 wi:=by ext x;exact x.2
 hi:=ModuleCat.kernelIsLimit _
 wπ:=by ext x;exact(sA_W _).mpr ⟨x,rfl⟩
 hπ:=ModuleCat.cokernelIsColimit (ofHom (sA_b3 W n))
private noncomputable def sA_ax (n) :W.homology n≅of A (sA_d W n⧸sA_e W n):=
 ShortComplex.homologyMapIso (W.isoSc' (n-1) n (n+1) ((ComplexShape.up ℤ).prev_eq' (sA_h n 1))
  ((ComplexShape.up ℤ).next_eq' rfl)) ≪≫(sA_aR W n).homologyIso
private noncomputable def sA_5 (n) :(W.homology n:Type u)≃ₗ[A](sA_d W n⧸sA_e W n):=
 (sA_ax W n).toLinearEquiv
private lemma sA_ce (a : K ⟶ L) (n):homologyMap a n≫(sA_ax L n).hom =(sA_ax K n).hom≫ofHom (sA_c a
 n):=by
 let b:=natIsoSc' (ModuleCat.{u} A) (ComplexShape.up ℤ) (n-1) n (n+1)
  ((ComplexShape.up ℤ).prev_eq' (sA_h n 1))
  ((ComplexShape.up ℤ).next_eq' rfl)
 let c:ShortComplex.LeftHomologyMapData
  ((shortComplexFunctor' _ _ (n-1) n (n+1)).map a)
  (sA_aR K n) (sA_aR L n):=
  { φK:=ofHom (sA_bF a n),φH:=ofHom (sA_c a n)
    commi:=rfl,commπ:=rfl
    commf':=by ext x;exact sA_A (sA_p a (n-1) n x).symm }
 have hL:_≫(sA_aR L n).homologyIso.hom =(sA_aR K n).homologyIso.hom≫ofHom (sA_c a n):=
  (congrArg (· ≫ _) c.homologyMap_eq).trans (by
   simp only[Category.assoc,Iso.inv_hom_id,Category.comp_id];rfl)
 have d:ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor _ _ n).map a) ≫
  ShortComplex.homologyMap (b.hom.app L) =
  ShortComplex.homologyMap (b.hom.app K)≫ShortComplex.homologyMap
   ((shortComplexFunctor' _ _ (n-1) n (n+1)).map a):=by
  rw[←ShortComplex.homologyMap_comp,b.hom.naturality a,ShortComplex.homologyMap_comp]
 exact(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) d).trans
  ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hL).trans (Category.assoc _ _ _).symm)))
private def sA_g (n : ℤ):Prop:=∀ z:W.X n,(W.d n (n+1)).hom z=0→∃ y:W.X (n-1),(W.d (n-1) n).hom y=z
private def sA_ak :Prop:=∀ n:ℤ,sA_g W n
private lemma sA_0 (n) :sA_g W n↔∀ c:sA_d W n⧸sA_e W n,c=0:=⟨fun h c=>by
 obtain⟨z,a,rfl⟩:=sA_o W n c;exact(sA_r W n a).mpr (h z a),
 fun h z a=>(sA_r W n a).mp (h (sA_m W n z a))⟩
private lemma sA_E {n} (h : sA_g K n) (c : sA_d K n ⧸ sA_e K n):c=0:=(sA_0 K n).mp h c
private lemma sA_az (X : ModuleCat.{u} A):IsZero X↔∀ x:X,x=0:=by
 rw[ModuleCat.isZero_iff_subsingleton]
 exact⟨fun h x => @Subsingleton.elim _ h x 0,fun h=>⟨fun x y=>(h x).trans (h y).symm⟩⟩
private lemma sA_aa (n) :IsZero (W.homology n)↔sA_g W n:=by
 rw[sA_az,sA_0]
 exact⟨fun h c=>by
  simpa using congrArg (sA_5 W n) (h ((sA_5 W n).symm c)),
  fun h x=>(sA_5 W n).injective (by rw[map_zero];exact h _)⟩
private lemma sA_ag {n} (h : IsZero (K.X n)):sA_g K n:=fun z _=>⟨0,by rw[map_zero,sA_z h z]⟩
private lemma sA_ao (n) :Module.Finite A (W.homology n)↔Module.Finite A (sA_d W n⧸sA_e W n):=
 ⟨fun _=>Module.Finite.equiv (sA_5 W n),fun _=>Module.Finite.equiv (sA_5 W n).symm⟩
private lemma sA_bg {n} (h : sA_g K n):Module.Finite A (sA_d K n⧸sA_e K n):=
 Module.Finite.of_surjective (0:A→ₗ[A] sA_d K n⧸sA_e K n) fun y=>⟨0,by rw[map_zero,sA_E h y]⟩
private def sA_B (a : K ⟶ L) (n : ℤ):Prop:=Bijective (sA_c a n)
private def sA_i (a : K ⟶ L):Prop:=∀ n:ℤ,sA_B a n
private lemma sA_ay [HasDerivedCategory (ModuleCat.{u} A)] {K : CochainComplex (ModuleCat.{u} A) ℤ}
 {L} (a : K ⟶ L):IsIso (DerivedCategory.Q.map a)↔sA_i a:=by
 rw[DerivedCategory.isIso_Q_map_iff_quasiIso,quasiIso_iff]
 refine forall_congr' fun n=>(quasiIsoAt_iff_isIso_homologyMap a n).trans ?_
 have h:ofHom (sA_c a n) =(sA_ax K n).inv≫homologyMap a n≫(sA_ax L n).hom:=by
  rw[sA_ce,Iso.inv_hom_id_assoc]
 refine⟨fun _ => ?_,fun b => ?_⟩
 · have _:IsIso (ofHom (sA_c a n)):=h▸inferInstance
   exact(ConcreteCategory.isIso_iff_bijective (ofHom (sA_c a n))).mp inferInstance
 have _:IsIso (ofHom (sA_c a n)):=(ConcreteCategory.isIso_iff_bijective (ofHom (sA_c a n))).mpr b
 have h2:homologyMap a n =(sA_ax K n).hom≫ofHom (sA_c a n)≫(sA_ax L n).inv:=by
  simp only[h,Category.assoc,Iso.hom_inv_id,Iso.hom_inv_id_assoc,Category.comp_id]
 exact h2▸inferInstance
private lemma sA_bb {X Y Z : Type u} {f : X → Y} {g : Y → Z}
 (e : Bijective f) (hfg : Bijective (g ∘ f)):Bijective g:=
 ⟨fun b a h=>by
  obtain⟨d,rfl⟩:=e.2 b;obtain⟨c,rfl⟩:=e.2 a;exact congrArg f (hfg.1 h),
  fun z=>let ⟨x,i⟩:=hfg.2 z;⟨f x,i⟩⟩
private lemma sA_bE {X Y Z : Type u} {f : X → Y} {g : Y → Z}
 (b : Bijective g) (hfg : Bijective (g ∘ f)):Bijective f:=
 ⟨fun _ _ h=>hfg.1 (congrArg g h),fun y=>let ⟨x,a⟩:=hfg.2 (g y);⟨x,b.1 a⟩⟩
private lemma sA_1 (e : K ≅ L) :sA_i e.hom:=fun n=>
 bijective_iff_has_inverse.mpr ⟨sA_c e.inv n,fun x=>sA_y ((sA_U e.hom e.inv n).symm.trans ((congrArg
  (sA_c · n) e.hom_inv_id).trans (sA_bc K n))) x,fun y=>sA_y ((sA_U e.inv e.hom n).symm.trans
  ((congrArg (sA_c · n) e.inv_hom_id).trans (sA_bc L n))) y⟩
private lemma sA_aE (d : K ⟶ L) {n} (hK : sA_g K n) (hL : sA_g L n):sA_B d n:=
 ⟨fun a b _=>(sA_E hK a).trans (sA_E hK b).symm,fun c=>⟨0,by rw[map_zero,sA_E hL c]⟩⟩
private lemma sA_af {b : K ⟶ L} {n} (h : sA_B b n):sA_g K n↔sA_g L n:=by
 rw[sA_0,sA_0]
 exact⟨fun hK c=>let ⟨a,d⟩:=h.2 c;by rw[←d,hK a,map_zero],
  fun hL a=>h.1 (by rw[map_zero];exact hL _)⟩
private lemma sA_k {i j k : ℤ} (b : i = j) (a : j = k) (x : W.X i):degreeCast W a (degreeCast W b
 x)=degreeCast W (b.trans a) x:=by
 subst b;subst a;rfl
private lemma sA_u {i} (h : i = i) (x : W.X i):degreeCast W h x=x:=rfl
private lemma sA_q {a d c b} (hi : a = d) (hj : c = b) (x : W.X a):(W.d d b).hom (degreeCast W hi
 x)=degreeCast W hj ((W.d a c).hom x):=by
 subst hi;subst hj;rfl
private lemma sA_an {i b a} (hj : b = a) (x : W.X i):(W.d i a).hom x=degreeCast W hj ((W.d i b).hom
 x):=by
 subst hj;rfl
private lemma sA_bi (a : K ⟶ L) {i j}
 (h : i = j) (x : K.X i):(a.f j).hom (degreeCast K h x)=degreeCast L h ((a.f i).hom x):=by
 subst h;rfl
private noncomputable def sA_aA (X : ℤ → ModuleCat.{u} A) (a : ∀ n : ℤ, X n →ₗ[A] X (n + 1)) (b : ∀
 (n : ℤ) (x : X n), a (n + 1) (a n x) = 0):CochainComplex (ModuleCat.{u} A) ℤ where
 X:=X
 d i j:=if h:i+1=j then ofHom (a i)≫eqToHom (congrArg X h) else 0
 shape _ _ hij:=dif_neg hij
 d_comp_d' i j k hij hjk:=by
  change i+1=j at hij;change j+1=k at hjk;subst hij;subst hjk
  rw[dif_pos rfl,dif_pos rfl,eqToHom_refl,eqToHom_refl,Category.comp_id,Category.comp_id]
  ext x;exact b i x
private lemma sA_aB (X : ℤ → ModuleCat.{u} A) (a : ∀ n : ℤ, X n →ₗ[A] X (n + 1)) (b : ∀ (n : ℤ) (x :
 X n), a (n + 1) (a n x) = 0) {i j} (h : i + 1 = j) (x : X i):((sA_aA X a b).d i j).hom x
 =degreeCast (sA_aA X a b) h (a i x):=by
 subst h;change((if h:i+1=i+1 then ofHom (a i)≫eqToHom (congrArg X h) else 0).hom x)=a i x
 rw[dif_pos rfl,eqToHom_refl,Category.comp_id];rfl
private noncomputable def sA_T (f : ∀ n : ℤ, K.X n →ₗ[A] L.X n) (a : ∀ (n) (x : K.X n),
 f (n + 1) ((K.d n (n + 1)).hom x) = (L.d n (n + 1)).hom (f n x)):K⟶L where
 f n:=ofHom (f n)
 comm' i j hij:=by change i+1=j at hij;subst hij;ext x;exact(a i x).symm
private noncomputable def sA_aC (e : ∀ n : ℤ, (K.X n : Type u) ≃ₗ[A] (L.X n : Type u))
 (a : ∀ (n) (x : K.X n),e (n + 1) ((K.d n (n + 1)).hom x) = (L.d n (n + 1)).hom (e n x)):K≅L where
 hom:=sA_T (fun n=>(e n).toLinearMap) a
 inv:=sA_T (fun n=>(e n).symm.toLinearMap) (fun n y=>(e (n+1)).injective (by
  change e (n+1) ((e (n+1)).symm _)=e (n+1) ((K.d n (n+1)).hom ((e n).symm y))
  rw[(e (n+1)).apply_symm_apply,a,(e n).apply_symm_apply]))
 hom_inv_id:=sA_ah fun n x=>(e n).symm_apply_apply x
 inv_hom_id:=sA_ah fun n y=>(e n).apply_symm_apply y
private lemma sA_aT :sA_a 0=1:=rfl
private lemma sA_C (m n : ℤ):sA_a (m+n)=sA_a m*sA_a n:=congrArg Units.val (zpow_add (-1:ℤˣ) m n)
private lemma sA_aN (n : ℤ):sA_a n*sA_a n=1:=by
 rw[←sA_C,←two_mul];change(((-1:ℤˣ)^(2*n):ℤˣ):ℤ)=1
 rw[zpow_mul];change(((1:ℤˣ)^n:ℤˣ):ℤ)=1;rw[one_zpow];rfl
private lemma sA_bw (n : ℤ):sA_a (n+1) = -sA_a n:=by rw[sA_C];exact mul_neg_one _
private lemma sA_bx (n : ℤ):sA_a (n-1) = -sA_a n:=by have h:=sA_bw (n-1);rw[sA_h] at h;omega
private lemma sA_7 {M : Type u} [AddCommGroup M] (n : ℤ) (x : M) :sA_a n•(sA_a n•x)=x:=by
 rw[smul_smul,sA_aN,one_zsmul]
private lemma sA_bY {M : Type u} [AddCommGroup M] (n : ℤ) (x : M) :sA_a n•x=0↔x=0:=
 ⟨fun h=>by rw[←sA_7 n x,h,smul_zero],fun h=>by rw[h,smul_zero]⟩
private lemma sA_aM (n : ℤ):sA_a (2*n)=1:=by rw[two_mul,sA_C,sA_aN]
private def sA_w {K₁ : CochainComplex (ModuleCat.{u} A) ℤ} {K₂} {a : CochainComplex (ModuleCat.{u}
 A) ℤ} (f : K₁ ⟶ K₂) (g : K₂ ⟶ a):Prop:=
 ∀ n:ℤ,Injective (f.f n).hom∧Surjective (g.f n).hom ∧∀ x:K₂.X n,(g.f n).hom x=0↔∃ y:K₁.X n,(f.f
  n).hom y=x
private lemma sA_a7 {K₁ : CochainComplex (ModuleCat.{u} A) ℤ} {K₂} {a : CochainComplex
 (ModuleCat.{u} A) ℤ} {f : K₁ ⟶ K₂} {g : K₂ ⟶ a} (h : sA_w f g) (n) (y : K₁.X n):(g.f n).hom ((f.f
 n).hom y)=0:=
 ((h n).2.2 _).mpr ⟨y,rfl⟩
private lemma sA_Y {K₁ : CochainComplex (ModuleCat.{u} A) ℤ} {K₂} {k : CochainComplex (ModuleCat.{u}
 A) ℤ} {f : K₁ ⟶ K₂} {g : K₂ ⟶ k} (h : sA_w f g) (n) (b : sA_d K₂ n ⧸ sA_e K₂ n):sA_c g n b=0↔∃
 a,sA_c f n a=b:=by
 obtain⟨o,d,rfl⟩:=sA_o K₂ n b;refine⟨fun q => ?_,fun⟨a,r⟩ => ?_⟩
 · rw[sA_I] at q;obtain⟨p,l⟩:=(sA_r k n _).mp q;obtain⟨j,m⟩:=(h (n-1)).2.1 p
   obtain⟨c,e⟩:=((h n).2.2 (o-(K₂.d (n-1) n).hom j)).mp (by rw[map_sub,←sA_p,m,l,sub_self])
   have i:(K₁.d n (n+1)).hom c=0:=(h (n+1)).1 (by
    rw[map_zero,←sA_p,e,map_sub,d,sA_V,sub_zero])
   refine⟨sA_m K₁ n c i,?_⟩
   rw[sA_I];exact(sA_al K₂ n _ d).mpr ⟨-j,by rw[map_neg,e];abel⟩
 · obtain⟨c,_,rfl⟩:=sA_o K₁ n a;rw[←r,sA_I,sA_I,sA_r];exact⟨0,by rw[map_zero,sA_a7 h n c]⟩
private lemma sA_am {K₁ K₂ b : CochainComplex (ModuleCat.{u} A) ℤ} {f : K₁ ⟶ K₂} {g : K₂ ⟶ b} (h :
 sA_w f g) (n) (c : sA_d b n ⧸ sA_e b n):∃(a:K₂.X n) (d:K₁.X (n+1)) (e:(b.d n (n+1)).hom ((g.f
 n).hom a)=0) (_:(K₁.d (n+1) (n+1+1)).hom d=0),sA_m b n ((g.f n).hom a) e=c ∧(f.f (n+1)).hom d=(K₂.d
 n (n+1)).hom a:=by
 obtain⟨m,e,rfl⟩:=sA_o b n c;obtain⟨a,k⟩:=(h n).2.1 m
 have i:(b.d n (n+1)).hom ((g.f n).hom a)=0:=by rw[k,e]
 obtain⟨d,j⟩:=((h (n+1)).2.2 ((K₂.d n (n+1)).hom a)).mp (by rw[←sA_p,i])
 have l:(K₁.d (n+1) (n+1+1)).hom d=0:=(h (n+1+1)).1 (by rw[map_zero,←sA_p,j,sA_V])
 exact⟨a,d,i,l,congrArg sA_s (sA_A k),j⟩
private lemma sA_b9 {K₁ K₂ a : CochainComplex (ModuleCat.{u} A) ℤ} {f : K₁ ⟶ K₂} {g : K₂ ⟶ a} (h :
 sA_w f g) (n) {d b : K₂.X n} {j c : K₁.X (n + 1)} (k : (a.d n (n + 1)).hom ((g.f n).hom d) = 0) (e
 : (a.d n (n + 1)).hom ((g.f n).hom b) = 0) (l : (K₁.d (n + 1) (n + 1 + 1)).hom j = 0) (i : (K₁.d (n
 + 1) (n + 1 + 1)).hom c = 0) (w : sA_m a n ((g.f n).hom d) k = sA_m a n ((g.f n).hom b) e) (r :
 (f.f (n + 1)).hom j = (K₂.d n (n + 1)).hom d) (m : (f.f (n + 1)).hom c = (K₂.d n (n + 1)).hom
 b):sA_m K₁ (n+1) j l=sA_m K₁ (n+1) c i:=by
 obtain⟨t,p⟩:=(sA_al a n k e).mp w;obtain⟨v,q⟩:=(h (n-1)).2.1 t
 obtain⟨s,o⟩:=((h n).2.2 (d-b-(K₂.d (n-1) n).hom v)).mp (by rw[map_sub,map_sub,←sA_p,q,p,sub_self])
 refine(sA_al K₁ (n+1) l i).mpr ⟨degreeCast K₁ (sA_D n 1).symm s,(h (n+1)).1 ?_⟩
 rw[←sA_p,sA_bi,sA_q K₂ (sA_D n 1).symm rfl,sA_u,o,map_sub,map_sub,sA_V,sub_zero,map_sub,r,m]
private noncomputable def sA_aJ {K₁ : CochainComplex (ModuleCat.{u} A) ℤ} {K₂} {a : CochainComplex
 (ModuleCat.{u} A) ℤ} {f : K₁ ⟶ K₂} {g : K₂ ⟶ a} (h : sA_w f g) (n) (c : sA_d a n ⧸ sA_e a n):sA_d
 K₁ (n+1)⧸sA_e K₁ (n+1):=
 let r:=sA_am h n c
 sA_m K₁ (n+1) ((r.choose_spec).choose) ((((r.choose_spec).choose_spec).choose_spec).choose)
private lemma sA_S {K₁ K₂ a : CochainComplex (ModuleCat.{u} A) ℤ} {f : K₁ ⟶ K₂} {g : K₂ ⟶ a} (h :
 sA_w f g) (n) {c : sA_d a n ⧸ sA_e a n} (d : K₂.X n) (b : K₁.X (n + 1)) (e : (a.d n (n + 1)).hom
 ((g.f n).hom d) = 0) (i : (K₁.d (n + 1) (n + 1 + 1)).hom b = 0) (l : sA_m a n ((g.f n).hom d) e =
 c) (j : (f.f (n + 1)).hom b = (K₂.d n (n + 1)).hom d):sA_aJ h n c=sA_m K₁ (n+1) b i:=by
 let r:=sA_am h n c
 have k:=(Classical.choose_spec ((r.choose_spec).choose_spec)).choose_spec
 exact sA_b9 h n _ e _ i (k.1.trans l.symm) k.2 j
private noncomputable def sA_R {K₁ : CochainComplex (ModuleCat.{u} A) ℤ} {K₂} {l : CochainComplex
 (ModuleCat.{u} A) ℤ} {f : K₁ ⟶ K₂} {g : K₂ ⟶ l} (h : sA_w f g) (n):(sA_d l n⧸sA_e l n)→ₗ[A](sA_d K₁
 (n+1)⧸sA_e K₁ (n+1)) where
 toFun:=sA_aJ h n
 map_add' s r:=by
  obtain⟨q,o,i,d,rfl,k⟩:=sA_am h n s;obtain⟨p,m,e,b,rfl,j⟩:=sA_am h n r
  rw[sA_S h n q o i d rfl k,sA_S h n p m e b rfl j]
  exact sA_S h n (q+p) (o+m) (by rw[map_add,map_add,i,e,add_zero]) (by rw[map_add,d,b,add_zero])
   (congrArg sA_s (sA_A (map_add _ _ _)))
   (by rw[map_add,map_add,k,j])
 map_smul' a c:=by
  obtain⟨x,z,v,t,rfl,w⟩:=sA_am h n c;rw[sA_S h n x z v t rfl w]
  exact sA_S h n (a•x) (a•z) (by rw[map_smul,map_smul,v,smul_zero]) (by rw[map_smul,t,smul_zero])
   (congrArg sA_s (sA_A (map_smul _ _ _)))
   (by rw[map_smul,map_smul,w])
private lemma sA_3 {K₁ : CochainComplex (ModuleCat.{u} A) ℤ} {K₂} {l : CochainComplex (ModuleCat.{u}
 A) ℤ} {f : K₁ ⟶ K₂} {g : K₂ ⟶ l} (h : sA_w f g) (n) (c : sA_d l n ⧸ sA_e l n):sA_R h n c=0↔∃ b,sA_c
 g n b=c:=by
 obtain⟨a,m,j,e,rfl,i⟩:=sA_am h n c;change sA_aJ h n _=0↔_
 rw[sA_S h n a m j e rfl i];refine⟨fun h0 => ?_,fun⟨b,s⟩ => ?_⟩
 · obtain⟨q,o⟩:=(sA_r K₁ (n+1) e).mp h0;set d:K₁.X n:=degreeCast K₁ (sA_D n 1) q
   have hdz:(K₂.d n (n+1)).hom (a-(f.f n).hom d)=0:=by
    rw[map_sub,←i,sA_p,sA_q K₁ (sA_D n 1) rfl,sA_u,o,sub_self]
   refine⟨sA_m K₂ n (a-(f.f n).hom d) hdz,?_⟩
   rw[sA_I];refine congrArg sA_s (sA_A ?_)
   change(g.f n).hom (a-(f.f n).hom d)=(g.f n).hom a;rw[map_sub,sA_a7 h n,sub_zero]
 · obtain⟨p,k,rfl⟩:=sA_o K₂ n b;rw[sA_I] at s
   have r:=sA_S h n p 0 (by rw[sA_p,k,map_zero]) (map_zero _) s (by rw[map_zero,k])
   rw[sA_S h n a m j e rfl i] at r;exact r.trans ((sA_r K₁ (n+1) _).mpr ⟨0,map_zero _⟩)
private lemma sA_X {K₁ : CochainComplex (ModuleCat.{u} A) ℤ} {K₂} {i : CochainComplex (ModuleCat.{u}
 A) ℤ} {f : K₁ ⟶ K₂} {g : K₂ ⟶ i} (h : sA_w f g) (n : ℤ) (a : sA_d K₁ (n + 1) ⧸ sA_e K₁ (n +
 1)):sA_c f (n+1) a=0↔∃ c,sA_R h n c=a:=by
 obtain⟨j,k,rfl⟩:=sA_o K₁ (n+1) a;refine⟨fun s => ?_,fun⟨c,r⟩ => ?_⟩
 · rw[sA_I] at s;obtain⟨p,m⟩:=(sA_r K₂ (n+1) _).mp s;set b:K₂.X n:=degreeCast K₂ (sA_D n 1) p
   have q:(f.f (n+1)).hom j=(K₂.d n (n+1)).hom b:=by rw[sA_q K₂ (sA_D n 1) rfl,sA_u,m]
   have d:(i.d n (n+1)).hom ((g.f n).hom b)=0:=by rw[sA_p,←q,sA_a7 h]
   exact⟨sA_m i n ((g.f n).hom b) d,sA_S h n b j d k rfl q⟩
 · obtain⟨b,o,d,l,rfl,e⟩:=sA_am h n c;change sA_aJ h n _=_ at r
   rw[sA_S h n b o d l rfl e] at r;rw[←r,sA_I,sA_r]
   exact⟨degreeCast K₂ (sA_D n 1).symm b,by
    rw[sA_q K₂ (sA_D n 1).symm rfl,sA_u,e]⟩
private lemma sA_bX {K₁ : CochainComplex (ModuleCat.{u} A) ℤ} {K₂} {i : CochainComplex
 (ModuleCat.{u} A) ℤ} {f : K₁ ⟶ K₂} {g : K₂ ⟶ i} (h : sA_w f g) {n} (e : sA_g K₂ n) (d : sA_g K₂ (n
 + 1)):Bijective (sA_R h n):=
 ⟨(sA_ab _).mpr fun c j=>by
  obtain⟨b,rfl⟩:=(sA_3 h n c).mp j;rw[sA_E e b,map_zero],
  fun a=>(sA_X h n a).mp (sA_E d _)⟩
private noncomputable def sA_n (k : ℤ) :CochainComplex (ModuleCat.{u} A) ℤ where
 X n:=W.X (n+k)
 d i j:=sA_a k•W.d (i+k) (j+k)
 shape i j hij:=by
  rw[W.shape (i+k) (j+k) (fun h=>hij (by change i+k+1=j+k at h;change i+1=j;omega)),smul_zero]
 d_comp_d' _ _ _ _ _:=by
  simp only[Preadditive.zsmul_comp,Preadditive.comp_zsmul,W.d_comp_d,smul_zero]
private noncomputable def sA_O (k n : ℤ) :(sA_d (sA_n W k) n⧸sA_e (sA_n W k) n) ≃ₗ[A](sA_d W
 (n+k)⧸sA_e W (n+k)):=by
 have b:∀ z:W.X (n+k),((sA_n W k).d n (n+1)).hom z=0↔(W.d (n+k) (n+k+1)).hom z=0:=fun z=>
  (sA_bY k _).trans (by
   have a:=add_right_comm n 1 k;rw[sA_an W a.symm]
   exact⟨fun e=>((sA_u W _ _).symm.trans (sA_k W a.symm a _).symm).trans ((congrArg (degreeCast W a)
    e).trans (map_zero _)),fun e=>e.symm▸map_zero _⟩)
 have a:n-1+k=n+k-1:=by omega
 have d:∀ z:W.X (n+k),(∃ y:W.X (n-1+k),((sA_n W k).d (n-1) n).hom y=z) ↔
  ∃ y:W.X (n+k-1),(W.d (n+k-1) (n+k)).hom y=z:=fun z=>
  ⟨fun ⟨y,g⟩=>⟨sA_a k•degreeCast W a y,by rwa[map_zsmul,sA_q W a rfl]⟩,
   fun⟨y,g⟩=>⟨sA_a k•degreeCast W a.symm y,by
    change sA_a k•(W.d _ _).hom _=z;rwa[map_zsmul,sA_7,sA_q W a.symm rfl]⟩⟩
 refine .ofBijective (mapQ (sA_e (sA_n W k) n) (sA_e W (n+k))
  ((sA_d (sA_n W k) n).subtype.codRestrict (sA_d W (n+k)) fun z=>(b z.1).mp z.2) (by
   rintro _ ⟨y,rfl⟩;obtain⟨y',h⟩:=(d _).mp ⟨y,rfl⟩;exact⟨y',sA_A h⟩))
  ⟨(sA_ab _).mpr fun c i => ?_,fun c => ?_⟩
 · obtain⟨z,f,rfl⟩:=sA_o (sA_n W k) n c;exact(sA_r _ n f).mpr ((d z).mpr ((sA_r _ _ _).mp i))
 · obtain⟨z,f,rfl⟩:=sA_o W (n+k) c;exact⟨sA_m (sA_n W k) n z ((b z).mpr f),rfl⟩
private noncomputable def sA_4 (b : K ⟶ L) :CochainComplex (ModuleCat.{u} A) ℤ:=
 sA_aA (fun n=>of A ((K.X (n+1):Type u)×(L.X n:Type u))) (fun n=>LinearMap.prod
  (-(K.d (n+1) (n+1+1)).hom∘ₗLinearMap.fst A (K.X (n+1)) (L.X n))
  ((b.f (n+1)).hom∘ₗLinearMap.fst A (K.X (n+1)) (L.X n) +(L.d n (n+1)).hom∘ₗLinearMap.snd A (K.X
   (n+1)) (L.X n)))
  (fun n a=>Prod.ext (by
   change -((K.d _ _).hom (-((K.d _ _).hom a.1)))=0;rw[map_neg,neg_neg,sA_V])
   (by
    change(b.f (n+1+1)).hom (-((K.d _ _).hom a.1)) +(L.d _ _).hom ((b.f (n+1)).hom a.1+(L.d n
     (n+1)).hom a.2)=0
    rw[map_neg,map_add,sA_p,sA_V,add_zero,neg_add_cancel]))
private lemma sA_aQ (b : K ⟶ L) (n) (a : (sA_4 b).X n) :((sA_4 b).d n (n+1)).hom a =(-(K.d (n+1)
 (n+1+1)).hom a.1,(b.f (n+1)).hom a.1+(L.d n (n+1)).hom a.2):=
 by unfold sA_4;exact sA_aB _ _ _ rfl a
private noncomputable def sA_aZ (b : K ⟶ L) :sA_4 b⟶sA_n K 1:=
 sA_T (fun n=>LinearMap.fst A (K.X (n+1)) (L.X n)) (fun n a=>by
  refine(congrArg Prod.fst (sA_aQ b n a)).trans ?_
  change -((K.d _ _).hom a.1)=(-1:ℤ)•(K.d _ _).hom a.1;rw[neg_one_zsmul])
private lemma sA_ae (a : K ⟶ L) :sA_w ((sA_T (fun n=>inr A (K.X (n+1)) (L.X n)) fun n v=>(Prod.ext
 (neg_eq_zero.mpr (map_zero (K.d (n+1) (n+1+1)).hom)).symm ((zero_add ((L.d n (n+1)).hom
 v)).symm.trans (congrArg (· + _) (map_zero (a.f (n+1)).hom).symm))).trans (sA_aQ a n (0,v)).symm))
 (sA_aZ a):=fun _=>
 ⟨fun _ _ h=>congrArg Prod.snd h,fun u=>⟨(u,0),rfl⟩,
  fun b=>⟨fun h=>⟨b.2,Prod.ext h.symm rfl⟩,fun⟨_,c⟩=>congrArg Prod.fst c.symm⟩⟩
private lemma sA_be (a : K ⟶ L) (n : ℤ) (c : sA_d (sA_n K 1) n ⧸ sA_e (sA_n K 1) n):sA_R (sA_ae a) n
 c=sA_c a (n+1) (sA_O K 1 n c):=by
 obtain⟨z,b,rfl⟩:=sA_o (sA_n K 1) n c;have hdz:(K.d (n+1) (n+1+1)).hom z=0:=(sA_bY 1 _).mp b
 have hfz:(L.d (n+1) (n+1+1)).hom ((a.f (n+1)).hom (z:K.X (n+1)))=0:=by
  rw[sA_p a (n+1) (n+1+1) z,hdz,map_zero]
 refine sA_S (sA_ae a) n ((z:K.X (n+1)),(0:L.X n)) ((a.f (n+1)).hom z) b hfz rfl ?_
 refine(Prod.ext ?_ ?_).trans (sA_aQ a n (z,0)).symm
 · change 0 = -((K.d _ _).hom z);rw[hdz,neg_zero]
 · change(a.f (n+1)).hom z=(a.f (n+1)).hom z+(L.d n (n+1)).hom 0;rw[map_zero,add_zero]
private lemma sA_b8 (c : K ⟶ L) (n) (d : Surjective (sA_c c n))
 (e : Injective (sA_c c (n + 1))):sA_g (sA_4 c) n:=by
 refine(sA_0 _ n).mpr fun b => ?_
 have hgb:sA_c (sA_aZ c) n b=0:=by
  have h0:sA_R (sA_ae c) n (sA_c (sA_aZ c) n b)=0:=(sA_3 (sA_ae c) n _).mpr ⟨b,rfl⟩;rw[sA_be] at h0
  exact(sA_O K 1 n).injective (by rw[map_zero];exact e (by rw[map_zero];exact h0))
 obtain⟨a,rfl⟩:=(sA_Y (sA_ae c) n b).mp hgb;clear hgb;obtain⟨c',rfl⟩:=d a;have f:n-1+1=n:=sA_h n 1
 revert c';rw[←f];intro c';refine(sA_X (sA_ae c) (n-1) _).mpr ⟨(sA_O K 1 (n-1)).symm c',?_⟩
 rw[sA_be,LinearEquiv.apply_symm_apply]
private lemma sA_bH {b : K ⟶ L} (a : sA_i b):sA_ak (sA_4 b):=fun n=>sA_b8 b n (a n).2 (a (n+1)).1
private noncomputable def sA_Z (A : Type u) [CommRing A] (N : Type u) [AddCommGroup N] [Module A N]
 (k):((sA_f A N k).X k:Type u)≃ₗ[A]N:=
 (singleObjXSelf (ComplexShape.up ℤ) k (of A N)).toLinearEquiv
private lemma sA_8 (N : Type u) [AddCommGroup N] [Module A N] {k n} (h : n ≠ k):IsZero ((sA_f A N
 k).X n):=
 isZero_single_obj_X (ComplexShape.up ℤ) k (of A N) n h
private lemma sA_aH (N : Type u) [AddCommGroup N] [Module A N] (k i j)
 (x : (sA_f A N k).X i):((sA_f A N k).d i j).hom x=0:=by
 by_cases a:i+1=j
 · by_cases hi:i=k
   · exact sA_z (sA_8 N (by omega)) _
   · rw[sA_z (sA_8 N hi) x,map_zero]
 · rw[(sA_f A N k).shape i j a];rfl
private noncomputable def sA_bZ (N : Type u) [AddCommGroup N] [Module A N] (k):(sA_d (sA_f A N k)
 k⧸sA_e (sA_f A N k) k)≃ₗ[A]N:=
 sA_N (liftQ _ ((sA_Z A N k).toLinearMap.comp (sA_d _ k).subtype) (by
  rintro _ ⟨y,rfl⟩;change sA_Z A N k (((sA_f A N k).d (k-1) k).hom y)=0;rw[sA_aH,map_zero]))
  ⟨(sA_ab _).mpr fun c b=>by
   obtain⟨z,a,rfl⟩:=sA_o _ k c
   exact(sA_r _ k a).mpr ⟨0,by
    rw[map_zero];exact((sA_Z A N k).injective (by rw[map_zero];exact b)).symm⟩,
   fun y=>⟨sA_m _ k ((sA_Z A N k).symm y) (sA_aH N k k (k+1) _),(sA_Z A N k).apply_symm_apply y⟩⟩
private lemma sA_aU (N : Type u) [AddCommGroup N] [Module A N] {k n : ℤ}
 (h : n ≠ k):sA_g (sA_f A N k) n:=
 sA_ag (sA_8 N h)
private lemma sA_v (K L : CochainComplex (ModuleCat.{u} A) ℤ) {n m} (h : n + 1 = m) (a : (sA_b K
 L).X n) (p) (x : K.X p):(((sA_b K L).d n m).hom a:∀ q:ℤ,K.X q→ₗ[A] L.X (q+m)) p x =(L.d (p+n)
 (p+m)).hom (a p x) - sA_a n•degreeCast L ((add_assoc p 1 n).trans (congrArg (p + ·) ((add_comm 1
 n).trans h))) (a (p+1) ((K.d p (p+1)).hom x)):=by
 exact congrArg (fun g:internalHomObj K L n⟶internalHomObj K L m=>(g.hom a:∀ q:ℤ,K.X q→ₗ[A] L.X
  (q+m)) p x) (dif_pos h)
private lemma sA_j {n} {b a : (sA_b K L).X n} (h : ∀ (p) (x : K.X p), b p x = a p x):b=a:=
 funext fun p=>sA_K (h p)
private noncomputable def sA_H {K₁ K₂} (f : K₁ ⟶ K₂)
 (L : CochainComplex (ModuleCat.{u} A) ℤ):sA_b K₂ L⟶sA_b K₁ L:=
 sA_T (fun n=>pi fun p=>(lcomp A (L.X (p+n)) (f.f p).hom).comp (proj p)) (fun n a=>sA_j fun p x=>by
  change((((sA_b K₂ L).d n (n+1)).hom a) p) ((f.f p).hom x) =(((sA_b K₁ L).d n (n+1)).hom _) p x
  rw[sA_v K₁ L rfl,sA_v K₂ L rfl,sA_p];rfl)
private noncomputable def sA_a4 (M : CochainComplex (ModuleCat.{u} A) ℤ) (L) (k):sA_b (sA_n M k)
 L≅sA_n (sA_b M L) (-k):=
 have m:∀{n:ℤ}(b:∀ p,M.X (p+k)→ₗ[A] L.X (p+n)){d c t:ℤ}(_:d=c)
  (h:d+n=t) (g:c+n=t){s:ℤ}(j:s=d+k) (i:s=c+k) (x:M.X s),
  degreeCast L h (b d (degreeCast M j x))=degreeCast L g (b c (degreeCast M i x)):=by
  rintro _ _ _ _ _ rfl _ _ _ _ _ _;rfl
 sA_aC (fun n=>
  { toFun:=fun b q=>sA_a (k*n)•(degreeCast L (by omega)).comp
     ((b (q-k)).comp (degreeCast M (sA_h q k).symm))
    map_add':=fun _ _=>sA_j fun _ _=>by
     change sA_a _•degreeCast L _ (_+_)=_;rw[map_add,smul_add];rfl
    map_smul':=fun (a:A) _=>sA_j fun _ _=>by
     change sA_a _•degreeCast L _ (a•_)=_;rw[map_smul,smul_comm];rfl
    invFun:=fun f p=>sA_a (k*n) •(degreeCast L (by omega:p+k+(n + -k)=p+n)).comp (f (p+k))
    left_inv:=fun b=>funext fun p=>sA_K fun (x:M.X (p+k))=>by
     change sA_a (k*n)•degreeCast L _ (sA_a (k*n)•degreeCast L _ _)=b p x;rw[map_zsmul,sA_7,sA_k]
     exact m b (sA_D p k) _ rfl _ rfl x
    right_inv:=fun (f:(sA_b M L).X (n + -k))=>sA_j fun q y=>by
     change sA_a (k*n)•degreeCast L _ (sA_a (k*n)•degreeCast L _ _)=f q y;rw[map_zsmul,sA_7,sA_k]
     have h0:∀{r}(o:r=q) (e:r+(n + -k)=q+(n + -k)),
      degreeCast L e (f r (degreeCast M o.symm y))=f q y:=by rintro _ rfl _;rfl
     exact h0 (sA_h q k) _ })
  (fun n b=>sA_j fun q y=>by
   change sA_a (k*(n+1))•degreeCast L _ ((((sA_b (sA_n M k) L).d n (n+1)).hom b) (q-k) _) =sA_a
    (-k)•(((sA_b M L).d (n + -k) (n+1 + -k)).hom _) q y
   refine(congrArg (fun z=>sA_a _•degreeCast L _ z) (sA_v (sA_n M k) L rfl b (q-k) _)).trans
    (Eq.trans ?_ (congrArg (sA_a (-k) • ·) (sA_v M L (by omega)
     (fun p=>sA_a (k*n)•(degreeCast L (by omega)).comp
      ((b (p-k)).comp (degreeCast M (sA_h p k).symm))) q y).symm))
   rw[show sA_a (-k)=sA_a k by
    rw[←mul_one (sA_a (-k)),←sA_aN k,←mul_assoc,←sA_C,neg_add_cancel,sA_aT,one_mul]]
   change sA_a (k*(n+1))•degreeCast L _ (_-sA_a n•degreeCast L _ (b (q-k+1) (sA_a k•(M.d _ _).hom
    (degreeCast M _ y)))) =sA_a k•((L.d _ _).hom (sA_a (k*n)•degreeCast L _ _) - sA_a (n +
    -k)•degreeCast L _ (sA_a (k*n)•degreeCast L _ _))
   simp only[map_sub,map_zsmul,smul_sub,smul_smul,sA_k,sA_q L (by omega:q-k+n=q+(n + -k))
    (by omega:q-k+(n+1)=q+(n+1 + -k)),
    sA_q M (sA_h q k).symm (by omega:q+1=q-k+1+k)]
   have l:sA_a (k*(n+1))*sA_a n*sA_a k =sA_a k*(sA_a (n + -k)*sA_a (k*n)):=by
    rw[←sA_C,←sA_C,←sA_C,←sA_C,
     show k*(n+1)+n+k=(k+(n + -k+k*n))+2*k by ring,
     sA_C,sA_aM,mul_one]
   refine congrArg₂ Sub.sub (congrArg (· • _) (by rw[←sA_C];congr 1;ring))
    ((congrArg (fun w=>_•degreeCast L _ w) (map_zsmul (b (q-k+1)) (sA_a k) _)).trans (by
     rw[map_zsmul,smul_smul];exact congrArg₂ (· • ·) l
      (m b (by omega:q-k+1=q+1-k) _ _ _ _ ((M.d q (q+1)).hom y)))))
private lemma sA_ar {K₁ : CochainComplex (ModuleCat.{u} A) ℤ} {K₂} {a : CochainComplex
 (ModuleCat.{u} A) ℤ} {f : K₁ ⟶ K₂} {g : K₂ ⟶ a} (h : sA_w f g) {I : CochainComplex (ModuleCat.{u}
 A) ℤ} (r : ∀ q : ℤ, Module.Injective A (I.X q)):sA_w (sA_H g I) (sA_H f I):=fun n=>
 ⟨fun d c b=>sA_j fun p z=>by
  obtain⟨y,rfl⟩:=(h p).2.1 z;exact sA_y (congrFun b p) y,
  fun k=>by
   have b:∀ p,∃ i:K₂.X p→ₗ[A] I.X (p+n),∀ y,i ((f.f p).hom y)=k p y:=fun p=>(r (p+n)).out (f.f
    p).hom (h p).1 (k p)
   exact⟨fun p=>(b p).choose,sA_j fun p y=>(b p).choose_spec y⟩,
  fun e=>⟨fun h0=>by
   have l:∀ p,ker (g.f p).hom≤ker (e p):=fun p x m=>by
    obtain⟨y,rfl⟩:=((h p).2.2 x).mp m;exact sA_y (congrFun h0 p) y
   refine⟨fun p=>(liftQ _ (e p) (l p)).comp ((g.f p).hom.quotKerEquivOfSurjective (h
    p).2.1).symm.toLinearMap,sA_j fun p x => ?_⟩
   let eqv:=(g.f p).hom.quotKerEquivOfSurjective (h p).2.1
   have o:eqv.symm ((g.f p).hom x)=sA_s x:=eqv.injective (eqv.apply_symm_apply _)
   exact congrArg (liftQ _ (e p) (l p)) o,
   fun⟨i,j⟩=>by
    rw[←j];exact sA_j fun p y=>by
     change i p ((g.f p).hom ((f.f p).hom y))=0;rw[sA_a7 h,map_zero]⟩⟩
private lemma sA_au {I} (hK : sA_ak K) (T : sA_ai I):sA_ak (sA_b K I):=fun n e C=>by
 obtain⟨⟨a,_,i⟩,G⟩:=T
 have q:∀(p:ℤ) (x:K.X p),(I.d (p+n) (p+(n+1))).hom (e p x) =
  sA_a n•degreeCast I (by omega) (e (p+1) ((K.d p (p+1)).hom x)):=fun p x=>
  sub_eq_zero.mp ((sA_v K I rfl e p x).symm.trans (by rw[C];rfl))
 have B:∀{r p t:ℤ}(_:r=p) (v:r+n=t) (s:p+n=t) (z:K.X r),
  degreeCast I v (e r z)=degreeCast I s (e p (degreeCast K ‹r=p› z)):=by
  rintro r _ _ rfl _ _ _;rfl
 let P (p:ℤ) (g:K.X p→ₗ[A] I.X (p+(n-1))):Prop:=∀ y:K.X (p-1),
  (I.d (p+(n-1)) (p+n)).hom (g ((K.d (p-1) p).hom y)) =
   sA_a n•(I.d (p+(n-1)) (p+n)).hom (degreeCast I (by omega) (e (p-1) y))
 have hst:∀ p g,P p g→∃ l:K.X (p+1)→ₗ[A] I.X (p+1+(n-1)),P (p+1) l ∧
  ∀ x,(I.d (p+(n-1)) (p+n)).hom (g x) +
   sA_a n•degreeCast I (by omega) (l ((K.d p (p+1)).hom x))=e p x:=
  fun p g D=>by
   let j:=(K.d p (p+1)).hom
   let o:K.X p→ₗ[A] I.X (p+1+(n-1)):=sA_a n •
    (degreeCast I (by omega:p+n=p+1+(n-1))).comp (e p-(I.d (p+(n-1)) (p+n)).hom.comp g)
   have J:ker j≤ker o:=fun x O=>by
    obtain⟨y,rfl⟩:=hK p x O;change sA_a n•degreeCast I _ (e p _-(I.d _ _).hom (g _))=0
    rw[D y,sA_q I (by omega) (by omega:p-1+(n+1)=p+n),q,map_zsmul,sA_7,sA_k,B (sA_h p 1) _ rfl,
     ←sA_an K (sA_h p 1) y];dsimp only[sA_u]
    rw[sub_self,map_zero,smul_zero]
   obtain⟨l,E⟩:=(G _).out (range j).subtype Subtype.val_injective
    ((liftQ _ o J).comp j.quotKerEquivRange.symm.toLinearMap)
   have N:∀ x,l (j x)=o x:=fun x=>(E (j.quotKerEquivRange (sA_s x))).trans
    (congrArg (liftQ _ o J) (j.quotKerEquivRange.symm_apply_apply _))
   refine⟨l,fun y => ?_,fun x => ?_⟩
   · have S:(K.d (p+1-1) (p+1)).hom y =j (degreeCast K (sA_D p 1) y):=(sA_q K (sA_D p 1) rfl y).symm
     rw[S,N];dsimp only[o,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.sub_apply]
     rw[map_zsmul,sA_q I (by omega) rfl,sA_u,map_sub,sA_V,sub_zero]
     exact congrArg (sA_a n • ·) ((sA_q I (by omega) rfl _).symm.trans (congrArg _
      (B (sA_D p 1) (by omega:p+1-1+n=p+1+(n-1)) (by omega) y).symm))
   · rw[N x];change _+sA_a n•degreeCast I _ (sA_a n•degreeCast I _ _)=_
     rw[map_zsmul,sA_7,sA_k];exact add_sub_cancel _ _
 let cF {c b:ℤ}(h:c=b) (f:K.X c→ₗ[A] I.X (c+(n-1))):
  K.X b→ₗ[A] I.X (b+(n-1)):=
  (degreeCast I (congrArg (· + (n-1)) h)).comp (f.comp (degreeCast K h.symm))
 have cP:∀{c b}(h:c=b) f,P c f→P b (cF h f):=by rintro _ _ rfl _ h;exact h
 let ch:∀ k:ℕ,{ g // P (a-n+k) g }:=Nat.rec
  ⟨0,fun y=>by
   rw[LinearMap.zero_apply,map_zero,sA_z (i _ (Or.inl (by change a-n+0-1+n<a;omega))) (e _ y),
    map_zero,map_zero,smul_zero]⟩
  fun k w=>⟨cF (by omega) ((hst _ w.1 w.2).choose),cP (by omega) _ ((hst _ w.1 w.2).choose_spec).1⟩
 refine⟨fun p=>if H:a-n≤p then cF (by omega) (ch (p-(a-n)).toNat).1 else 0,
  sA_j fun p x=>(sA_v K I (sA_h n 1) _ p x).trans ?_⟩
 rw[sA_bx,neg_smul,sub_neg_eq_add];by_cases H:a-n≤p
 · rw[dif_pos H,dif_pos (by omega:a-n≤p+1)];set k:=(p-(a-n)).toNat;have d:a-n+(k:ℤ)=p:=by omega
   have F:∀ m,m=k+1→∀(Q:a-n+(m:ℤ)=p+1) z,cF Q (ch m).1 z =
    cF (congrArg (· + 1) d) ((hst _ (ch k).1 (ch k).2).choose) z:=by
    rintro _ rfl _ _;dsimp only[ch,cF,LinearMap.comp_apply];simp only[sA_k]
   rw[F _ (by omega:(p+1-(a-n)).toNat=k+1) (by omega)];dsimp only[cF,LinearMap.comp_apply]
   rw[sA_q I _ (congrArg (· + n) d),←sA_q K d.symm (congrArg (· + 1) d).symm,sA_k,show e p
    x=degreeCast I (congrArg (· + n) d) (e (a-n+k) (degreeCast K d.symm x)) from B d.symm rfl
    (congrArg (· + n) d) x,←((hst _ (ch k).1 (ch k).2).choose_spec).2 (degreeCast K d.symm x),
    map_add,map_zsmul,sA_k]
 · exact(sA_z (i _ (Or.inl (by omega))) _).trans (sA_z (i _ (Or.inl (by omega))) _).symm
private def sA_ad {m n} (h : m = n) :(sA_d W m⧸sA_e W m)≃ₗ[A](sA_d W n⧸sA_e W n):=h▸.refl A _
private lemma sA_6 {K₁ : CochainComplex (ModuleCat.{u} A) ℤ} {K₂} {I : CochainComplex (ModuleCat.{u}
 A) ℤ} {f : K₁ ⟶ K₂} (E : sA_i f) (C : sA_ai I):sA_i (sA_H f I):=fun n=>by
 have B:=sA_au (sA_bH E) C;have o:=sA_ar (sA_ae f) C.2;let t:=sA_a4 K₁ I 1
 let e:=(sA_N _ (sA_1 t (n+1))) ≪≫ₗ
  sA_O _ (-1) (n+1)≪≫ₗsA_ad _ (by omega:n+1 + -1=n)
 have w:⇑(sA_c (sA_H f I) n)=e ∘sA_R o n:=funext fun c=>by
  obtain⟨b,g,rfl⟩:=sA_o (sA_b K₂ I) n c
  let d:(sA_b (sA_4 f) I).X n:=fun p=>(b p).comp (LinearMap.snd A _ _)
  let a:(sA_b (sA_n K₁ 1) I).X (n+1):=fun p=>
   -(sA_a n•(degreeCast I (by omega)).comp ((b (p+1)).comp (f.f (p+1)).hom))
  have k:((sA_H (sA_aZ f) I).f (n+1)).hom a =((sA_b (sA_4 f) I).d n (n+1)).hom d:=sA_j fun p v=>by
   have D:=sub_eq_zero.mp ((sA_v K₂ I rfl b p v.2).symm.trans (by rw[g];rfl))
   rw[sA_v _ I rfl];change -(sA_a n•degreeCast I _ _) =(I.d _ _).hom (b p v.2) -
    sA_a n•degreeCast I _ (b (p+1) (((sA_4 f).d p (p+1)).hom v).2)
   rw[D,sA_aQ];dsimp only;rw[map_add,map_add,smul_add];abel
  have h:((sA_b _ I).d (n+1) (n+1+1)).hom a=0:=(o (n+1+1)).1 (by rw[map_zero,←sA_p,k,sA_V])
  have l:(t.hom.f (n+1)).hom a=degreeCast (sA_b K₁ I) (by omega)
   (((sA_H f I).f n).hom b):=sA_j fun q y=>by
   change sA_a (1*(n+1))•degreeCast I _ (-(sA_a n•degreeCast I _ _))=_
   rw[one_mul,sA_bw,map_neg,map_zsmul,smul_neg,neg_smul,neg_neg,sA_7,sA_k]
   have:∀{r m}(w:r=q) (s:n=m) (e:r+n=q+m),
    degreeCast I e (b r ((f.f r).hom (degreeCast K₁ w.symm y))) =
    (degreeCast (sA_b K₁ I) s (((sA_H f I).f n).hom b)) q y:=by
    rintro _ _ rfl rfl _;rfl
   exact this (sA_h q 1) (by omega) _
  have x:∀{m}(s:m=n) (z:(sA_b K₁ I).X m) j i,
   sA_ad _ s (sA_m _ m z j)=sA_m _ n (degreeCast _ s z) i:=by
   rintro _ rfl _ _ _;rfl
  refine((x (by omega) ((t.hom.f (n+1)).hom a) _ (by
   rw[l,sA_k,sA_u,sA_p,g,map_zero])).trans
   (congrArg sA_s (sA_A ((congrArg (degreeCast (sA_b K₁ I) _) l).trans
    (sA_k (sA_b K₁ I) _ _ _))))).symm.trans
   (congrArg e (sA_S o n d a g h rfl k)).symm
 change Bijective ⇑(sA_c (sA_H f I) n);rw[w];exact e.bijective.comp (sA_bX o (B n) (B (n+1)))
end
section
open Function Finset HahnSeries IsLocalization IsLocalRing Algebra
private lemma sB_e.{v, w} {R : Type v} {M : Type w} [CommSemiring R] [Semiring M] [Algebra R M] (r :
 R) (x : M) :r•x=algebraMap R M r*x:=Algebra.smul_def r x
private lemma sB_m {R : Type u} [CommRing R] [IsDomain R] {s : R} (h : s ∈ nonZeroDivisors R) :
 algebraMap R (FractionRing R) s≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors h
private lemma sB_j {R : Type u} [CommRing R] [IsDomain R] {w : R} (h : Irreducible w) (n : ℕ) :
 algebraMap R (FractionRing R) (w^n)≠0:=
 sB_m (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n h.ne_zero))
private noncomputable def sB_c (R : Type u) [CommRing R] [IsLocalRing R]:=
 algebraMapSubmonoid (AdicCompletion (maximalIdeal R) R) (nonZeroDivisors R)
private noncomputable def sB_a {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] :
 FractionRing R→+*Localization (sB_c R):=fracToCompletedRingHom R
private lemma sB_h {R : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] (a : R) :
 sB_a (algebraMap R (FractionRing R) a)=algebraMap _ _ (algebraMap R (AdicCompletion (maximalIdeal
  R) R) a):=
 lift_eq _ a
private lemma sB_s {X Y : Type u} {f g : X → Y} (h : ∀ x, f x = g x) (b : Bijective g) :
 Bijective f:=⟨fun _ _ e=>b.1 ((h _).symm.trans (e.trans (h _))),
 fun y=>let ⟨x,e⟩:=b.2 y;⟨x,(h x).trans e⟩⟩
private lemma sB_t {R S : Type} [Semiring R] [Semiring S] (f : R →+* S) (h : Injective f) (p : ℕ)
 [CharP R p] :CharP S p:=
 ⟨fun n=>by rw[←map_natCast f,←map_zero f,h.eq_iff,CharP.cast_eq_zero_iff R p]⟩
variable {K : Type} [Field K]
private lemma sB_k {a b : K⟦ℤ⟧} (h : ∀ m, a.coeff m = b.coeff m) :a=b:=HahnSeries.ext (funext h)
private lemma sB_W :(Set.Ici (0:ℤ)).IsPWO:=Set.isPWO_iff_isWF.mpr
 (Subrelation.wf (r:=InvImage (·< ·) fun x:Set.Ici (0:ℤ)=>x.1.toNat)
  (fun {a b} (h:(a:ℤ)< b)=>(Int.toNat_lt a.2).mpr ((Int.toNat_of_nonneg b.2).symm▸h))
  (InvImage.wf _ Nat.lt_wfRel.wf))
private lemma sB_E {a : Type} (s : Finset a) (g : a → K⟦ℤ⟧) (m : ℤ) :
 (∑ i∈s,g i).coeff m=∑ i∈s,(g i).coeff m:=
 map_sum (AddMonoidHom.mk' (fun f:K⟦ℤ⟧=>f.coeff m) fun _ _=>rfl) g s
private lemma sB_p (d : ℤ) (g : K⟦ℤ⟧) (m : ℤ) :(single d (1:K)*g).coeff m=g.coeff (m-d):=by
 rw[coeff_mul];by_cases h:g.coeff (m-d)=0
 · exact(sum_eq_zero fun x a=>if e:x.1=d then by
    rw[show x.2=m-d by have:=(mem_antidiagonal.mp a).2.2;omega,h,mul_zero]
    else by rw[coeff_single_of_ne e,zero_mul]).trans h.symm
 · exact(sum_eq_single (d,m-d) (fun x a ne=>by
    rw[coeff_single_of_ne fun e=>ne (Prod.ext e (by
     have:=(mem_antidiagonal.mp a).2.2;omega)),zero_mul])
    fun c=>absurd (mem_antidiagonal.mpr ⟨by simp,mem_support.mpr h,by omega⟩) c).trans
    (by rw[coeff_single_same,one_mul])
private lemma sB_4 {p : ℕ} (b : p.Prime) [CharP K p] (g : K⟦ℤ⟧) (m : ℤ) :∃ c:K,(g^p).coeff m=c^p:=by
 by_cases t:g=0;· exact⟨0,by simp[t,b.ne_zero]⟩
 have _:Fact p.Prime:=⟨b⟩;have _:=sB_t (HahnSeries.C:K→+*K⟦ℤ⟧) C_injective p
 let a:=g.order;let h:=single (-a) 1*g;let M:=m-p*a
 let u:K⟦ℤ⟧:=∑ n∈Icc 0 M,single n (h.coeff n);let v:=h-u
 have s:∀ n,n<0∨n≤M→ v.coeff n=0:=fun n _=>by
  change h.coeff n-u.coeff n=0;rw[sB_E];by_cases l:0≤ n
  · rw[sum_eq_single n (fun _ _ i=>coeff_single_of_ne i.symm)
     (fun c=>absurd (mem_Icc.mpr ⟨l,by omega⟩) c),coeff_single_same,sub_self]
  · rw[sum_eq_zero fun _ i=>coeff_single_of_ne (by have:=(mem_Icc.mp i).1;omega),
     sB_p,coeff_eq_zero_of_lt_order (by omega),sub_self]
 have r:∀ k:ℕ,1≤ k→∀ n,n<0∨n≤M→(v^k).coeff n=0:=fun k=>Nat.rec (fun h=>(Nat.not_succ_le_zero 0
  h).elim)
  (fun k D _ n A=>if z:k=0 then by subst z;rw[pow_one];exact s n A else by
   rw[pow_succ,coeff_mul];refine sum_eq_zero fun x B=>?_
   have:=(mem_antidiagonal.mp B).2.2;by_cases l:x.2<0∨x.2≤M;· rw[s x.2 l,mul_zero]
   rw[D (by omega) x.1 (by omega),zero_mul]) k
 have w:g=single a 1*(u+v):=by rw[add_sub_cancel,←mul_assoc,single_mul_single];simp
 rw[w,mul_pow,single_pow,one_pow,show (p•a:ℤ)=p*a by
  simp[mul_comm],sB_p,
  add_pow_char,coeff_add,r p b.pos M (.inr le_rfl),add_zero,sum_pow_char,sB_E]
 by_cases j:∃ q∈Icc 0 M,p•q=M
 · rcases j with⟨q,o,j⟩
   exact⟨h.coeff q,by rw[sum_eq_single q (fun _ _ i=>by
    rw[single_pow,coeff_single_of_ne fun e=>i (mul_left_cancel₀ (Nat.cast_ne_zero.mpr b.ne_zero)
     (by rw[←nsmul_eq_mul,←nsmul_eq_mul];exact e.symm.trans j.symm))])
    (fun c=>absurd o c),single_pow,j,coeff_single_same]⟩
 · exact⟨0,(sum_eq_zero fun i y=>by
    rw[single_pow,coeff_single_of_ne fun e=>j ⟨i,y,e.symm⟩]).trans (zero_pow b.ne_zero).symm⟩
private noncomputable def sB_I (L : Subfield K) :Subfield K⟦ℤ⟧:=
 (⟨⟨⟨fun g:L⟦ℤ⟧=>⟨fun m=>(g.coeff m).1,g.isPWO_support.mono fun _ h=>
  mem_support.mpr fun z=>mem_support.mp h (congrArg Subtype.val z)⟩,sB_k fun m=>by
   change ((1:L⟦ℤ⟧).coeff m).1=(1:K⟦ℤ⟧).coeff m
   simp only[←single_zero_one,coeff_single];split_ifs<;>rfl⟩,
  fun a b=>sB_k fun m=>by
   change ((a*b).coeff m).1=_;rw[coeff_mul,AddSubmonoidClass.coe_finsetSum,coeff_mul]
   refine sum_congr (Finset.ext fun _=>?_) fun _ _=>rfl
   simp only[Finset.mem_antidiagonal]
   exact and_congr (not_congr Subtype.ext_iff) (and_congr (not_congr Subtype.ext_iff)
    Iff.rfl)⟩,rfl,fun _ _=>rfl⟩:L⟦ℤ⟧→+*K⟦ℤ⟧).fieldRange
private lemma sB_w (L : Subfield K) {g : K⟦ℤ⟧} :
 g∈sB_I L↔∀ m,g.coeff m∈L:=⟨fun⟨f,hf⟩ m=>hf▸(f.coeff m).2,
 fun h=>show ∃ _:L⟦ℤ⟧,_=g from⟨⟨fun m=>⟨g.coeff m,h m⟩,g.isPWO_support.mono fun _ a=>
  mem_support.mpr fun z=>mem_support.mp a (sA_A z)⟩,rfl⟩⟩
private lemma sB_3 {F i : Type} [Field F] (v : i) :
 ∃ d:FractionRing (MvPolynomial i F)→+FractionRing (MvPolynomial i F),
  (∀ a:MvPolynomial i F,d (algebraMap _ _ a)=algebraMap _ _ (MvPolynomial.pderiv v a))∧
  ∀ x y,d (x*y)=x*d y+y*d x:=by
 let P:=MvPolynomial i F;let K:=FractionRing P;let j:=algebraMap P K
 let D:Derivation F P P:=MvPolynomial.pderiv v;let s:=fun x:K=>sec (nonZeroDivisors P) x
 let f:K→K:=fun x=>(j (D (s x).1)-x*j (D (s x).2.1))/j (s x).2.1
 have g:∀ x,j (s x).2.1≠0:=fun x=>sB_m (s x).2.2
 have c:∀ x,x*j (s x).2.1=j (s x).1:=fun x=>(mul_comm x _).trans (sec_spec' (nonZeroDivisors P)
  x).symm
 have h:∀ x,f x*j (s x).2.1=j (D (s x).1)-x*j (D (s x).2.1):=fun x=>div_mul_cancel₀ _ (g x)
 have k:∀{x a b},x*j b=j a→ f x*j b=j (D a)-x*j (D b):=fun {x a b} e=>by
  have m:(s x).1*b=a*(s x).2.1:=IsFractionRing.injective P K (by
   rw[map_mul,map_mul];linear_combination -j b*c x+j (s x).2.1*e)
  have l:=congrArg (j∘D) m;simp only[comp_apply,Derivation.leibniz,smul_eq_mul,map_add,map_mul] at l
  exact mul_right_cancel₀ (g x) (by linear_combination j b*h x+l-j (D (s x).2.1)*e+j (D b)*c x)
 refine⟨AddMonoidHom.mk' f fun x y=>mul_right_cancel₀ (mul_ne_zero (g x) (g y)) ?_,
  fun a=>by simpa[j,map_one,D.map_one_eq_zero] using k (b:=1) (by rw[map_one,mul_one]:j a*j 1=j a),
  fun x y=>mul_right_cancel₀ (mul_ne_zero (g x) (g y)) ?_⟩
 · have t:=k (by
    simp only[map_add,map_mul];linear_combination j (s y).2.1*c x+j (s x).2.1*c y:
    (x+y)*j ((s x).2.1*(s y).2.1)=j ((s x).1*(s y).2.1+(s y).1*(s x).2.1))
   simp only[Derivation.leibniz,smul_eq_mul,map_add,map_mul] at t
   linear_combination t-j (s y).2.1*h x-j (s x).2.1*h y-j (D (s y).2.1)*c x-j (D (s x).2.1)*c y
 · have t:=k (by
    simp only[map_mul];linear_combination x*j (s x).2.1*c y+j (s y).1*c x:
    x*y*j ((s x).2.1*(s y).2.1)=j ((s x).1*(s y).1))
   simp only[Derivation.leibniz,smul_eq_mul,map_add,map_mul] at t;change f (x*y)*_=(x*f y+y*f x)*_
   linear_combination t-x*j (s x).2.1*h y-y*j (s y).2.1*h x-j (D (s y).1)*c x-j (D (s x).1)*c y
private lemma sB_y {R : Type} [CommRing R] (d : R →+ R) (h : ∀ x y, d (x * y) = x * d y + y * d x)
 (x : R) :
 ∀ n:ℕ,d (x^n)=n*x^(n-1)*d x
 | 0=>by simp[show d 1=0 by simpa using h 1 1]
 | 1=>by simp
 | n+2=>by rw[pow_succ,h,sB_y d h x (n+1)];push_cast;ring
private noncomputable def sB_u (d : K →+ K) :K⟦ℤ⟧→+K⟦ℤ⟧:=
 AddMonoidHom.mk' (fun g=>⟨fun m=>d (g.coeff m),g.isPWO_support.mono fun _ a=>
  mem_support.mpr fun h=>mem_support.mp a (h▸d.map_zero)⟩) fun _ _=>sB_k fun _=>d.map_add _ _
private lemma sB_5 (d : K →+ K) (h : ∀ x y, d (x * y) = x * d y + y * d x) (a b : K⟦ℤ⟧) :sB_u d
 (a*b)=a*sB_u d b+b*sB_u d a:=sB_k fun m=>by
 let _:=Classical.propDecidable;have i:∀ u:K⟦ℤ⟧,(sB_u d u).support⊆u.support:=fun u _ c=>
  mem_support.mpr fun z=>mem_support.mp c ((congrArg d z).trans d.map_zero)
 have j:∀{u v:K⟦ℤ⟧},u.support⊆a.support→ v.support⊆b.support→
  (u*v).coeff m=∑ x∈antidiagonal a.isPWO_support b.isPWO_support m,u.coeff x.1*v.coeff x.2:=
  fun {u v} p q=>coeff_mul.trans (sum_subset
   (fun _ c=>let ⟨a,b,e⟩:=mem_antidiagonal.mp c;mem_antidiagonal.mpr ⟨p a,q b,e⟩)
   fun x c l=>if g:u.coeff x.1=0 then by
    rw[g,zero_mul]
    else mul_eq_zero_of_right _ (not_not.mp fun k=>l (mem_antidiagonal.mpr
     ⟨mem_support.mpr g,mem_support.mpr k,(mem_antidiagonal.mp c).2.2⟩)))
 rw[mul_comm b];change d ((a*b).coeff m)=(a*_).coeff m+(_*b).coeff m
 rw[coeff_mul,map_sum,j .rfl (i b),j (i a) .rfl,←sum_add_distrib]
 exact sum_congr rfl fun x _=>(h _ _).trans (by rw[mul_comm (b.coeff x.2)];rfl)
private lemma sB_T {R : Type} [CommRing R] [IsDomain R] {p : ℕ} (u : p.Prime) [CharP R p] {t : R} (F
 : t ≠ 0) :∀{e:ℕ} (D:Fin e→R→+R)
 (_:∀ j x y,D j (x*y)=x*D j y+y*D j x) (f:Fin e→R)
 (_:∀ j i,D j (f i)=if i=j then t else 0) (c:(Fin e→Fin p)→R)
 (_:∀ j a,D j (c a)=0),(∑ a,c a*∏ j,f j^(a j).1)=0→∀ a,c a=0
 | 0,_,_,_,_,c,_,hs,a=>by
  rwa[sum_eq_single a (fun b _ h=>absurd (Subsingleton.elim b a) h)
   (fun h=>absurd (mem_univ a) h),Fintype.prod_empty,mul_one] at hs
 | e+1,D,hL,f,hf,c,hc,hs,a=>by
  have B:D 0 1=0:=by simpa using hL 0 1 1
  have q:∀ m< p,∀ g:ℕ→R,(∀ r≤ m,D 0 (g r)=0)→ (∑ r∈range (m+1),g r*f 0^r)=0→∀ r≤ m,g r=0:=fun m=>by
   induction m with
   | zero=>intro _ g _ h r l;obtain rfl:=Nat.le_zero.mp l;simpa using h
   | succ m A=>
    intro I g v h;have E:=(congrArg (D 0) h).trans (D 0).map_zero
    rw[sum_range_succ',map_add,pow_zero,mul_one,v 0 (Nat.zero_le _),add_zero,map_sum,
     show ∑ r∈range (m+1),D 0 (g (r+1)*f 0^(r+1))=(∑ r∈range (m+1),g (r+1)*((r+1:ℕ):R)*f 0^r)*t from
      (sum_congr rfl fun r l=>by
       rw[hL 0,v _ (by have:=mem_range.mp l;omega),mul_zero,add_zero,
        sB_y _ (hL 0),hf 0 0,if_pos rfl,Nat.add_sub_cancel];ring).trans (sum_mul _ _ _).symm] at E
    have w:=A (by omega) (fun r=>g (r+1)*((r+1:ℕ):R)) (fun r l=>by
      rw[hL 0,v _ (by omega),Nat.rec (motive:=fun k=>D 0 (k:R)=0) (by simp)
       (fun k H=>by rw[Nat.cast_succ,map_add,H,B,add_zero]) (r+1),mul_zero,mul_zero,add_zero])
     ((mul_eq_zero.mp E).resolve_right F)
    have n:∀ r,1≤ r→ r≤ m+1→ g r=0:=fun r q l=>
     (mul_eq_zero.mp (by simpa[Nat.sub_add_cancel q] using w (r-1) (by omega))).resolve_right
      fun z=>Nat.not_dvd_of_pos_of_lt q (by omega) ((CharP.cast_eq_zero_iff R p r).mp z)
    intro r l;rcases r with _ | r
    · rwa[sum_range_succ',sum_eq_zero fun i w=>by
       rw[n _ (by omega) (by have:=mem_range.mp w;omega),zero_mul],zero_add,pow_zero,mul_one] at h
    · exact n _ (by omega) l
  let g:ℕ→R:=fun r=>if l:r< p then ∑ b:Fin e→Fin p,c (Fin.cons ⟨r,l⟩ b)*∏ j,f j.succ^(b j).1 else 0
  have o:=q (p-1) (Nat.sub_lt u.pos one_pos) g (fun r _=>by
    dsimp only[g];rw[dif_pos (by have:=u.pos;omega),map_sum]
    refine sum_eq_zero fun b _=>?_;rw[hL 0,hc,mul_zero,add_zero]
    suffices ∀ s:Finset (Fin e),D 0 (∏ j∈s,f j.succ^(b j).1)=0 by rw[this,mul_zero]
    intro s;refine Finset.induction_on s B fun j s G A=>?_
    rw[prod_insert G,hL 0,A,sB_y _ (hL 0),hf,if_neg j.succ_ne_zero];simp)
   (by
    rw[show p-1+1=p from Nat.sub_add_cancel u.pos,←Fin.sum_univ_eq_sum_range]
    refine(Eq.trans (by
     simp_rw[show ∀ r:Fin p,g r.1*f 0^r.1=∑ b,c (Fin.cons r b)*(∏ j,f j.succ^(b j).1)*f 0^r.1
      from fun r=>by dsimp only[g];rw[dif_pos r.2,sum_mul],←Fintype.sum_prod_type']
     exact Fintype.sum_equiv (Fin.consEquiv fun _=>Fin p) _ _ fun⟨r,b⟩=>by
      change c (Fin.cons r b)*_*_=c (Fin.cons r b)*∏ j,f j^((Fin.cons r b:Fin (e+1)→Fin p) j).1
      rw[Fin.prod_univ_succ,Fin.cons_zero];simp only[Fin.cons_succ];ring) hs))
   (a 0).1 (by have:=(a 0).2;omega)
  dsimp only[g] at o;rw[dif_pos (a 0).2] at o
  simpa[Fin.cons_self_tail] using sB_T u F (fun j=>D j.succ) (fun j=>hL j.succ) (fun j=>f j.succ)
   (fun j i=>(hf _ _).trans (if_congr Fin.succ_inj rfl rfl))
   (fun b=>c (Fin.cons (a 0) b)) (fun j _=>hc j.succ _) o (Fin.tail a)
end
section
open Polynomial
private lemma sB_8 {F : Type} [Field F] {p : ℕ} (w : p.Prime) [CharP F p] (E : Subfield F) {g : F}
 (l : g ^ p ∈ E) (D : g ∉ E) :
 LinearIndependent E (fun r:Fin p=>g^r.1):=by
 have _:Fact p.Prime:=⟨w⟩;have _:=sB_t (C:F→+*F[X]) C_injective p
 have c:aeval g (X^p-C (⟨g^p,l⟩:E))=0:=by rw[map_sub,map_pow,aeval_X,aeval_C];exact sub_self _
 have m:IsIntegral E g:=⟨_,monic_X_pow_sub_C _ w.ne_zero,c⟩;let q:=minpoly E g;let j:=algebraMap E F
 obtain⟨k,u,e⟩:=(dvd_prime_pow (irreducible_X_sub_C g).prime p).mp (by
  rw[sub_pow_char,←C.map_pow];have:=map_dvd j (minpoly.dvd E g c)
  rwa[Polynomial.map_sub,Polynomial.map_pow,map_X,map_C] at this:q.map j∣(X-C g)^p)
 have b:q.map j=(X-C g)^k:=eq_of_monic_of_associated ((minpoly.monic m).map j) ((monic_X_sub_C
  g).pow k) e
 have o:0< k:=Nat.pos_of_ne_zero fun z=>(minpoly.degree_pos m).ne'
  (by rw[←degree_map_eq_of_injective j.injective q,b,z,pow_zero,degree_one])
 have t:k=p:=by_contra fun v=>D (by
  have y:j (q.coeff (k-1))=-k*g:=by
   rw[←coeff_map,b,sub_eq_add_neg,←C_neg,coeff_X_add_C_pow,show k-(k-1)=1 by
    omega,
    pow_one,show k.choose (k-1)=k by
     cases k with | zero=>omega | succ n=>exact n.choose_succ_self_right];ring
  have s:-(k:F)≠0:=neg_ne_zero.mpr fun z=>
   Nat.not_dvd_of_pos_of_lt o (lt_of_le_of_ne u v) ((CharP.cast_eq_zero_iff F p k).mp z)
  rw[show g=(-(k:F))⁻¹*j (q.coeff (k-1)) by rw[y,inv_mul_cancel_left₀ s]]
  exact E.mul_mem (E.inv_mem (E.neg_mem (natCast_mem E k))) (q.coeff _).2)
 have h:q.natDegree=p:=by
  rw[←natDegree_map_eq_of_injective j.injective q,b,t,
   natDegree_pow' (by simp[leadingCoeff_X_sub_C]),natDegree_X_sub_C,mul_one]
 refine Fintype.linearIndependent_iff.mpr fun a B r=>?_
 have A:(∑ i:Fin p,C (a i)*X^i.1)=0:=by_contra fun x=>
  not_lt_of_ge (minpoly.degree_le_of_ne_zero E g x (by
   simp only[map_sum,map_mul,map_pow,aeval_C,aeval_X];exact B))
   ((degree_sum_fin_lt a).trans_eq (by rw[degree_eq_natDegree (minpoly.ne_zero m),h]))
 simpa[finsetSum_coeff,coeff_C_mul,coeff_X_pow,←Fin.ext_iff] using congrArg (·.coeff r.1) A
end
section
open Function Finset HahnSeries IsLocalization IsLocalRing Submodule
private noncomputable def sB_N {F : Type} [Field F] {p e : ℕ} (l : p.Prime) (K : Subfield F) (h : ∀
 u : F, u ^ p ∈ K) (f : Fin e → F) :Subfield F:=
 let g:(Fin e→Fin p)→F:=fun a=>∏ j,f j^(a j).1;let W:=span K (Set.range g)
 have q:(1:F)∈W:=subset_span ⟨fun _=>⟨0,l.pos⟩,by simp[g]⟩
 have n:∀{a b},a∈W→ b∈W→ a*b∈W:=fun {a b} s t=>
  span_induction (fun _ ⟨u,hu⟩=>hu▸span_induction (fun _ ⟨v,hv⟩=>hv▸by
   let c:K:=⟨∏ j,(f j^p)^(((u j).1+(v j).1)/p),K.prod_mem fun j _=>K.pow_mem (h _) _⟩
   let r:Fin e→Fin p:=fun j=>⟨((u j).1+(v j).1) % p,Nat.mod_lt _ l.pos⟩;have o:g u*g v=c•g r:=by
    change (∏ j,f j^(u j).1)*∏ j,f j^(v j).1=(∏ j,(f j^p)^(((u j).1+(v j).1)/p))*∏ j,f j^(r j).1
    rw[←prod_mul_distrib,←prod_mul_distrib]
    exact prod_congr rfl fun j _=>by rw[←pow_add,←pow_mul,←pow_add,Nat.div_add_mod]
   exact o▸W.smul_mem c (subset_span ⟨_,rfl⟩))
   (by simp) (fun _ _ _ _ x y=>mul_add (g u) _ _▸W.add_mem x y)
   (fun c x _ y=>(mul_left_comm (g u) c.1 x).symm▸W.smul_mem c y) t)
  (by simp) (fun _ _ _ _ x y=>add_mul _ _ b▸W.add_mem x y)
  (fun c x _ y=>(mul_assoc c.1 x b).symm▸W.smul_mem c y) s
 {carrier:=W,mul_mem':=n,one_mem':=q,add_mem':=W.add_mem,
  zero_mem':=W.zero_mem,neg_mem':=W.neg_mem,
  inv_mem':=fun {x} w=>by
   by_cases k:x=0;· simp[k]
   exact(show x⁻¹=(⟨(x^p)⁻¹,K.inv_mem (h x)⟩:K)•x^(p-1) from mul_right_cancel₀ k (by
     change _=(x^p)⁻¹*_*x;rw[inv_mul_cancel₀ k,mul_assoc,←pow_succ,
      Nat.sub_add_cancel l.pos,inv_mul_cancel₀ (pow_ne_zero p k)]))▸
    W.smul_mem _ (Nat.rec (motive:=fun m=>x^m∈W) (by rwa[pow_zero]) (fun _ i=>pow_succ x _▸n i w)
     _)}
private lemma sB_aj {F : Type} [Field F] {p e : ℕ} (q : p.Prime) [CharP F p] (s : Subfield F) (J : ∀
 u : F, u ^ p ∈ s) (f : Fin e → F) (T : LinearIndependent s (fun a : Fin e → Fin p => ∏ j, f j ^ (a
 j).1)) :
 ∃ K:Subfield F,s≤K∧Module.rank K F=(p^e:Cardinal.{0}):=by
 let _:=Classical.propDecidable;let l:(Fin e→Fin p)→F:=fun a=>∏ j,f j^(a j).1
 obtain⟨K,o⟩:=zorn_le₀ {L | s≤L∧LinearIndependent L l} fun c t D=>if z:c.Nonempty then by
   obtain⟨N,n⟩:=z;have _:Nonempty c:=⟨⟨N,n⟩⟩;have O:Directed (·≤ ·) (fun x:c=>x.1):=fun a b=>
    (D.total a.2 b.2).elim (fun h=>⟨b,h,le_rfl⟩) fun h=>⟨a,le_rfl,h⟩
   refine⟨⨆ x:c,x.1,⟨(t n).1.trans (le_iSup (fun x:c=>x.1) ⟨N,n⟩),
    Fintype.linearIndependent_iff.mpr fun a B=>?_⟩,fun L A=>le_iSup (fun x:c=>x.1) ⟨L,A⟩⟩
   choose R H using fun u=>(Subfield.mem_iSup_of_directed O).mp (a u).2
   obtain⟨M,V⟩:=O.finset_le (univ.image R)
   exact fun u=>sA_A (congrArg (Subtype.val:M.1→F) (Fintype.linearIndependent_iff.mp (t M.2).2
    (fun v=>⟨(a v).1,V _ (mem_image_of_mem R (mem_univ v)) (H v)⟩) B u))
  else ⟨s,⟨le_rfl,T⟩,fun L A=>absurd ⟨L,A⟩ z⟩
 have k:∀ u,u^p∈K:=fun u=>o.1.1 (J u);have i:∀{m} (v:Fin m→F),K≤ sB_N q K k v:=fun v x W=>mul_one x▸
  (span K (Set.range fun a:Fin _→Fin p=>∏ j,v j^(a j).1)).smul_mem ⟨x,W⟩
   (subset_span ⟨fun _=>⟨0,q.pos⟩,by simp only[pow_zero,prod_const_one]⟩)
 refine⟨K,o.1.1,?_⟩
 suffices hs:⊤≤ span K (Set.range l) by
  rw[←(Module.Basis.mk o.1.2 hs).mk_eq_rank'',Cardinal.mk_fintype]
  simp only[Fintype.card_pi,prod_const,Fintype.card_fin,card_fin,Nat.cast_pow]
 intro g _;by_contra P;let E:=sB_N q K k f;let S:=sB_N q K k fun _:Fin 1=>g
 have G:=sB_8 q E (i f (k g)) P
 have I:LinearIndependent S l:=Fintype.linearIndependent_iff.mpr fun a B=>by
  choose c t using fun u=>span_induction (p:=fun w _=>∃ c:Fin p→K,w=∑ r,(c r).1*g^r.1)
   (by rintro _ ⟨v,rfl⟩;exact⟨Pi.single (v 0) 1,by
    rw[sum_eq_single (v 0) (fun _ _ h=>by simp[Pi.single_eq_of_ne h]) fun h=>absurd (mem_univ _)
     h];simp⟩)
   ⟨0,by simp⟩ (by rintro _ _ _ _ ⟨x,rfl⟩ ⟨y,rfl⟩;exact⟨x+y,by simp[add_mul,sum_add_distrib]⟩)
   (by rintro x _ _ ⟨y,rfl⟩;exact⟨x•y,by change x.1*_=_;simp[mul_sum,mul_assoc]⟩)
   (a u).2
  have U:∑ r:Fin p,(⟨∑ u,(c u r).1*l u,E.sum_mem fun u _=>
   E.mul_mem (i f (c u r).2) (subset_span ⟨u,rfl⟩)⟩:E)•g^r.1=0:=by
   change ∑ r,(∑ u,(c u r).1*l u)*g^r.1=0
   simp_rw[sum_mul,mul_right_comm _ (l _)];rw[sum_comm,show (∑ x,∑ y,(c x y).1*g^y.1*l x)=∑ x,a x•l
    x from sum_congr rfl fun x _=>by rw[←sum_mul,←t];rfl];exact B
  exact fun u=>sA_A ((t u).trans (sum_eq_zero fun r _=>by
   rw[Fintype.linearIndependent_iff.mp o.1.2 (c · r) (congrArg Subtype.val
    (Fintype.linearIndependent_iff.mp G _ U r)) u];simp))
 exact P (i f (o.le_of_ge ⟨o.1.1.trans (i _),I⟩ (i _) (subset_span ⟨fun _=>⟨1,q.one_lt⟩,by simp⟩)))
private def sB_i {k : Type} [Field k] (K : Subfield k⟦ℤ⟧) :Subring k⟦ℤ⟧ where
 carrier:={g∈K | ∀ m<0,g.coeff m=0}
 mul_mem' a b:=⟨K.mul_mem a.1 b.1,fun m _=>coeff_mul.trans (sum_eq_zero fun x c=>by
  have:=(mem_antidiagonal.mp c).2.2;by_cases h:x.1<0;· rw[a.2 _ h,zero_mul]
  rw[b.2 _ (by omega),mul_zero])⟩
 one_mem':=⟨K.one_mem,fun _ h=>by rw[←single_zero_one];exact coeff_single_of_ne h.ne⟩
 add_mem' a b:=⟨K.add_mem a.1 b.1,fun m h=>by simp[a.2 m h,b.2 m h]⟩
 zero_mem':=⟨K.zero_mem,fun _ _=>rfl⟩
 neg_mem' a:=⟨K.neg_mem a.1,fun m h=>by simp[a.2 m h]⟩
private lemma sB_F {k : Type} [Field k] {K : Subfield k⟦ℤ⟧} {a : sB_i K} :IsUnit a↔a.1.coeff 0≠0:=
 ⟨fun⟨u,hu⟩ c=>zero_ne_one (α:=k) (by
  have e:(a.1*u.inv.1).coeff 0=1:=(congrArg (fun x:sB_i K=>x.1.coeff 0) (hu▸u.val_inv)).trans
   (by change (1:k⟦ℤ⟧).coeff 0=1;rw[←single_zero_one,coeff_single_same])
  rwa[coeff_mul,sum_eq_zero fun x g=>by
   have:=(mem_antidiagonal.mp g).2.2;rcases lt_trichotomy x.1 0 with h | h | h
   · rw[a.2.2 _ h,zero_mul]
   · rw[h,c,zero_mul]
   · rw[u.inv.2.2 _ (by omega),mul_zero]] at e),
  fun c=>by
   have b:a.1≠0:=fun h=>c (by simp[h]);have i:a.1.order=0:=le_antisymm (order_le_of_coeff_ne_zero c)
    (not_lt.mp fun h=>coeff_order_eq_zero.not.mpr b (a.2.2 _ h))
   exact⟨⟨a,⟨a.1⁻¹,K.inv_mem a.2.1,fun m _=>coeff_eq_zero_of_lt_order (by
    have:=order_mul b (inv_ne_zero b)
    rw[mul_inv_cancel₀ b,←single_zero_one,order_single one_ne_zero] at this;omega)⟩,
    sA_A (mul_inv_cancel₀ b),sA_A (inv_mul_cancel₀ b)⟩,rfl⟩⟩
private lemma sB_0 {k : Type} [Field k] (K : Subfield k⟦ℤ⟧) (r : ∀ m c, single m c ∈ K) :
 ∃ t:sB_i K,(∀ n:ℕ,(t^n).1=single (n:ℤ) 1)∧Irreducible t∧IsDiscreteValuationRing (sB_i K):=by
 let A:=sB_i K;let t:A:=⟨single 1 1,r 1 1,fun _ _=>coeff_single_of_ne (by omega)⟩
 have i:∀ n:ℕ,(t^n:A).1=single (n:ℤ) 1:=fun n=>Nat.rec single_zero_one.symm
  (fun m y=>by change (t^m:A).1*single 1 1=_;rw[y,single_mul_single,one_mul];push_cast;rfl) n
 have l:Irreducible t:=⟨sB_F.not.mpr (not_not.mpr (coeff_single_of_ne zero_ne_one)),fun a b e=>by
  by_cases o:IsUnit a;· exact .inl o
  by_cases q:IsUnit b;· exact .inr q
  have p:=congrArg (fun x:A=>x.1.coeff 1) e;change (single 1 (1:k)).coeff 1=(a.1*b.1).coeff 1 at p
  rw[coeff_single_same,coeff_mul,sum_eq_zero fun x w=>by
   have:=(mem_antidiagonal.mp w).2.2;rcases lt_trichotomy x.1 0 with h | h | h
   · rw[a.2.2 _ h,zero_mul]
   · rw[h,not_not.mp (sB_F.not.mp o),zero_mul]
   · rcases(show x.2≤0 by omega).lt_or_eq with g | g
     · rw[b.2.2 _ g,mul_zero]
     · rw[g,not_not.mp (sB_F.not.mp q),mul_zero]] at p
  exact absurd p one_ne_zero⟩
 exact⟨t,i,l,.ofHasUnitMulPowIrreducibleFactorization ⟨t,l,fun {a} o=>by
  have j:a.1≠0:=fun h=>o (sA_A h);let n:=a.1.order.toNat
  have s:(n:ℤ)=a.1.order:=Int.toNat_of_nonneg (not_lt.mp fun h=>coeff_order_eq_zero.not.mpr j (a.2.2
   _ h))
  obtain⟨u,v⟩:=sB_F (a:=⟨single (-(n:ℤ)) 1*a.1,K.mul_mem (r _ 1) a.2.1,fun _ _=>
   (sB_p _ _ _).trans (coeff_eq_zero_of_lt_order (by omega))⟩).mpr (by
   change (single _ _*a.1).coeff 0≠0;rw[sB_p,zero_sub,neg_neg,s];exact coeff_order_eq_zero.not.mpr
    j)
  exact⟨n,u,sA_A (by
   rw[v];change (t^n:A).1*(single (-(n:ℤ)) 1*a.1)=a.1;rw[i,←mul_assoc,single_mul_single];simp)⟩⟩⟩
private lemma sB_ai {k : Type} [Field k] (K : Subfield k⟦ℤ⟧) (I : ∀ m c, single m c ∈ K)
 [IsDiscreteValuationRing (sB_i K)] :
 ∃ f:AdicCompletion (maximalIdeal (sB_i K)) (sB_i K)→+*k⟦ℤ⟧,
  (∀ a:sB_i K,f (algebraMap _ _ a)=a.1)∧Injective f∧∀ g:k⟦ℤ⟧,(∀ m<0,g.coeff m=0)→∃ y,f y=g:=by
 obtain⟨t,w,J,_⟩:=sB_0 K I;let A:=sB_i K;let F:=maximalIdeal A;let D:=AdicCompletion F A
 have o:∀(n:ℕ) (a:A),a∈(F^n•⊤:Submodule A A)↔∀ m:ℤ,m< n→ a.1.coeff m=0:=fun n a=>by
  rw[Ideal.smul_eq_mul,Ideal.mul_top,show F=Ideal.span {t} from
   (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp J,
   Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact⟨fun⟨b,hb⟩ m _=>by
   rw[hb];change ((t^n:A).1*b.1).coeff m=0;rw[w,sB_p];exact b.2.2 _ (by omega),
   fun h=>⟨⟨single (-(n:ℤ)) 1*a.1,K.mul_mem (I _ 1) a.2.1,fun _ _=>(sB_p _ _ _).trans (h _ (by
    omega))⟩,
    sA_A (by change a.1=(t^n:A).1*_;rw[w,←mul_assoc,single_mul_single];simp)⟩⟩
 let s:D→ ℤ→ k:=fun y m=>if 0≤ m then (y.1 (m.toNat+1)).out.1.coeff m else 0
 have q:∀(z:D) n,sA_s (z.1 n).out=z.1 n:=fun _ _=>Quotient.out_eq _
 have l:∀{y:D} {m:ℤ} {n:ℕ} {a:A},0≤ m→ m< n→ sA_s a=y.1 n→ s y m=a.1.coeff m:=
  fun {y m n a} B R N=>(if_pos B).trans (sub_eq_zero.mp ((o _ _).mp ((sA_W _).mp (by
   have r:sA_s a=y.1 (m.toNat+1):=by rw[←y.2 (by omega:m.toNat+1≤ n),←N];rfl
   exact(map_sub (F^(m.toNat+1)•⊤:Submodule A A).mkQ _ _).trans (sub_eq_zero.mpr ((q y _).trans
    r.symm)))) m (by omega)))
 let L:D→ k⟦ℤ⟧:=fun y=>⟨s y,sB_W.mono fun _ h=>not_lt.mp fun c=>mem_support.mp h (if_neg c.not_ge)⟩
 let _:=Classical.decEq k;have E:∀(m:ℤ) {u v:k⟦ℤ⟧},(∀ i<0,u.coeff i=0)→(∀ i<0,v.coeff i=0)→
  (u*v).coeff m=∑ i∈Icc 0 m,u.coeff i*v.coeff (m-i):=fun m {u v} hu hv=>
  coeff_mul.trans ((sum_subset (fun p H=>by
   have ⟨a,b,e⟩:=mem_antidiagonal.mp H
   have:=not_lt.mp fun c=>mem_support.mp a (hu _ c);have:=not_lt.mp fun c=>mem_support.mp b (hv _ c)
   exact mem_image.mpr ⟨p.1,mem_Icc.mpr ⟨by omega,by omega⟩,Prod.ext rfl (by omega)⟩) fun p H S=>
    if a:u.coeff p.1=0 then by
     rw[a,zero_mul] else mul_eq_zero_of_right _ (not_not.mp fun b=>
     S (mem_antidiagonal.mpr ⟨mem_support.mpr a,mem_support.mpr b,by
      rcases mem_image.mp H with⟨_,_,rfl⟩;omega⟩))).trans (sum_image fun _ _ _ _ e=>(Prod.mk.inj
       e).1))
 let f:D→+*k⟦ℤ⟧:=
  {toFun:=L
   map_zero':=sB_k fun m=>if h:0≤ m then l h (n:=m.toNat+1) (by omega) (a:=0) rfl else if_neg h
   map_one':=sB_k fun m=>if h:0≤ m then l h (n:=m.toNat+1) (by omega) (a:=1) rfl
    else (if_neg h).trans (show 0=(single 0 (1:k)).coeff m from (coeff_single_of_ne (by
     omega)).symm)
   map_add':=fun x y=>sB_k fun m=>if h:0≤ m then by
    let n:=m.toNat+1
    exact(l h (n:=n) (by omega) (a:=(x.1 n).out+(y.1 n).out) (by
     change sA_s _+sA_s _=x.1 n+y.1 n;rw[q,q])).trans
     (by change _+_=s x m+s y m;rw[l h (by omega) (q x n),l h (by omega) (q y n)])
    else by change s _ m=s x m+s y m;simp[s,h]
   map_mul':=fun x y=>sB_k fun m=>(if h:0≤ m then by
    let n:=m.toNat+1
    refine(l h (n:=n) (by omega) (a:=(x.1 n).out*(y.1 n).out) (by
     change sA_s _*sA_s _=x.1 n*y.1 n;rw[q,q])).trans
     ((E m (x.1 n).out.2.2 (y.1 n).out.2.2).trans (sum_congr rfl fun i O=>?_))
    have:=mem_Icc.mp O;rw[←l this.1 (by omega) (q x n),←l (by omega) (by omega) (q y n)]
    else (if_neg h).trans (by rw[Icc_eq_empty (by omega),sum_empty])).trans
     (E m (fun _ c=>if_neg c.not_ge) fun _ c=>if_neg c.not_ge).symm}
 exact⟨f,fun a=>sB_k fun m=>
  if h:0≤ m then l h (n:=m.toNat+1) (by omega) rfl else (if_neg h).trans (a.2.2 m (not_le.mp
   h)).symm,
  (injective_iff_map_eq_zero f).mpr fun y T=>AdicCompletion.ext fun n=>by
   rw[←q y n];exact(sA_W _).mpr ((o n _).mpr fun m B=>
    if h:0≤ m then (l h B (q y n)).symm.trans (congrArg (·.coeff m) T)
    else (y.1 n).out.2.2 m (not_le.mp h)),
  fun g M=>by
   let G:ℕ→A:=fun n=>⟨∑ i∈range n,single (i:ℤ) (g.coeff i),K.sum_mem fun _ _=>I _ _,
    fun m _=>(sB_E _ _ m).trans (sum_eq_zero fun _ _=>coeff_single_of_ne (by omega))⟩
   have r:∀(n:ℕ) (m:ℤ),m< n→(G n).1.coeff m=g.coeff m:=fun n m B=>
    if h:0≤ m then (sB_E _ _ m).trans ((sum_eq_single m.toNat (fun _ _ _=>coeff_single_of_ne (by
     omega))
     fun c=>absurd (mem_range.mpr (by omega)) c).trans (by
      rw[Int.toNat_of_nonneg h,coeff_single_same]))
    else ((G n).2.2 m (not_le.mp h)).trans (M m (not_le.mp h)).symm
   exact⟨⟨fun n=>sA_s (G n),fun {i j} P=>sub_eq_zero.mp ((sA_W (F^i•⊤:Submodule A A)).mpr
    ((o i (G j-G i)).mpr fun m B=>sub_eq_zero.mpr ((r j m (by omega)).trans (r i m B).symm)))⟩,
    sB_k fun m=>if h:0≤ m then (l h (n:=m.toNat+1) (by omega) rfl).trans
     (r _ m (by omega)) else (if_neg h).trans (M m (not_le.mp h)).symm⟩⟩
private lemma sB_ah {k : Type} [Field k] (K : Subfield k⟦ℤ⟧) (D : ∀ m c, single m c ∈ K) :
 ∃ _:IsDiscreteValuationRing (sB_i K),completionDegree (sB_i K)=Module.rank K k⟦ℤ⟧:=by
 let _:=Classical.decEq k⟦ℤ⟧;obtain⟨t,j,E,i⟩:=sB_0 K D;let _:=i;refine⟨i,?_⟩;let A:=sB_i K
 obtain⟨f,l,v,B⟩:=sB_ai K D
 have _:IsLocalization (sB_c A) (Localization (sB_c A)):=Localization.isLocalization
 let g:Localization (sB_c A)→+*k⟦ℤ⟧:=lift (M:=sB_c A) (g:=f) fun⟨_,a,o,e⟩=>
  e▸(l a).symm▸IsUnit.mk0 _ fun z=>nonZeroDivisors.ne_zero o (sA_A z)
 have p:∀ x:k⟦ℤ⟧,∃ n:ℕ,(∀ m<0,(single (n:ℤ) 1*x).coeff m=0)∧t^n∈nonZeroDivisors A:=
  fun x=>⟨if x=0 then 0 else (-min x.order 0).toNat,fun m _=>(sB_p _ _ _).trans
   (if h:x=0 then by simp[h] else by
    rw[if_neg h];exact coeff_eq_zero_of_lt_order (by
     have:=min_le_left x.order 0;have:=min_le_right x.order 0;omega)),
   mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ E.ne_zero)⟩
 obtain⟨r,q⟩:∃ r:FractionRing A≃+*K,∀ b:A,(r (algebraMap A _ b)).1=b.1:=by
  let u:A→+*K:=⟨⟨⟨fun a=>⟨a.1,a.2.1⟩,rfl⟩,fun _ _=>rfl⟩,rfl,fun _ _=>rfl⟩
  let F:FractionRing A→+*K:=lift (M:=nonZeroDivisors A) (g:=u) fun s=>
   IsUnit.mk0 (u s.1) fun z=>nonZeroDivisors.ne_zero s.2 (sA_A (show s.1.1=0 from congrArg
    Subtype.val z))
  exact⟨.ofBijective F ⟨F.injective,fun⟨x,hx⟩=>let ⟨n,hn,htn⟩:=p x
   ⟨mk' _ ⟨_,K.mul_mem (D _ 1) hx,hn⟩ ⟨t^n,htn⟩,
    (lift_mk'_spec _ _ _ _).mpr (sA_A (by change single (n:ℤ) 1*x=(t^n:A).1*x;rw[j]))⟩⟩,
   fun b=>congrArg Subtype.val (show F (algebraMap A _ b)=u b from lift_eq (M:=nonZeroDivisors A) _
    b)⟩
 have o:∀ b:A,g (sB_a (algebraMap A _ b))=b.1:=fun b=>by
  rw[sB_h];exact(lift_eq (M:=sB_c A) _ _).trans (l b)
 let _:Module (FractionRing A) (Localization (sB_c A)):=RingHom.toModule (fracToCompletedRingHom A)
 exact rank_eq_of_equiv_equiv (R:=FractionRing A) (R':=K) (M:=Localization (sB_c A)) (M₁:=k⟦ℤ⟧) r
  (RingEquiv.ofBijective g ⟨(injective_iff_map_eq_zero g).mpr fun z G=>by
   obtain⟨⟨y,s⟩,e⟩:=mk'_surjective (sB_c A) z;change mk' _ y s=z at e;rw[←e] at G ⊢
   rw[v (((lift_mk'_spec _ y 0 s).mp G).trans ((mul_zero _).trans f.map_zero.symm)),mk'_zero],
   fun x=>let ⟨n,hn,htn⟩:=p x;let ⟨y,hy⟩:=B _ hn
    ⟨mk' _ y (⟨_,_,htn,rfl⟩:sB_c A),(lift_mk'_spec _ _ _ _).mpr (by rw[hy,l,j])⟩⟩).toAddEquiv
     r.bijective fun c z=>
   (g.map_mul (sB_a c) z).trans (congrArg (· *g z) (by
    obtain⟨⟨a,s⟩,rfl⟩:=mk'_surjective (nonZeroDivisors A) c
    refine mul_left_cancel₀ (fun w=>nonZeroDivisors.ne_zero s.2 (sA_A w):s.1.1≠0) ?_
    rw[←o s.1,←map_mul,←map_mul,mk'_spec',o a,o s.1];symm
    rw[←q s.1,←Subfield.coe_mul,←map_mul,mk'_spec',q]))
private lemma sB_9 (p e : ℕ) (D : p.Prime) :
 ∃(k:Type) (_:Field k) (_:CharP k p) (g:ℕ→Subfield k) (xv:Fin e×ℕ→ k) (o:Fin e×ℕ→ k→+k),
  (∀{a b},a≤ b→ g a≤ g b)∧(∀ c,∃ N,c∈g N)∧(∀ c:k,c^p∈g 0)∧
  (∀ u,(∀ a b,o u (a*b)=a*o u b+b*o u a)∧∀ v,o u (xv v)=if v=u then 1 else 0)∧
  ∀ j N {c},c∈g N→ o (j,N) c=0:=by
 have _:(Ideal.span {(p:ℤ)}).IsMaximal:=PrincipalIdealRing.isMaximal_of_irreducible
  (Prime.irreducible ⟨Nat.cast_ne_zero.mpr D.ne_zero,fun u=>D.ne_one (Int.natAbs_of_isUnit u),
   fun _ _ h=>(D.dvd_mul.mp (by rw[←Int.natAbs_mul];exact Int.natCast_dvd.mp h)).imp
    Int.natCast_dvd.mpr Int.natCast_dvd.mpr⟩)
 let r:=ℤ⧸Ideal.span {(p:ℤ)};let _:Field r:=Ideal.Quotient.field _
 have _:CharP r p:=⟨fun n=>by
  rw[←Int.cast_natCast,show ((n:ℤ):r)=Ideal.Quotient.mk _ (n:ℤ) from rfl,
  Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,Int.natCast_dvd_natCast]⟩
 let P:=MvPolynomial (Fin e×ℕ) r;let k:=FractionRing P;let s:=algebraMap P k
 have _:=sB_t (MvPolynomial.C:r→+*P) (MvPolynomial.C_injective _ _) p
 have _:=sB_t s (IsFractionRing.injective P k) p;let g:ℕ→Subfield k:=fun N=>
  Subfield.closure ({c | ∃ x:k,x^p=c}∪{c | ∃ j,∃ n<N,s (.X (j,n))=c})
 have l:∀{a b},a≤ b→ g a≤ g b:=fun h=>Subfield.closure_mono
  (Set.union_subset_union_right _ fun _ ⟨j,n,B,e⟩=>⟨j,n,B.trans_le h,e⟩)
 choose o m using fun v:Fin e×ℕ=>sB_3 (F:=r) v
 refine⟨k,inferInstance,inferInstance,g,fun v=>s (.X v),o,l,fun c=>?_,
  fun c=>Subfield.subset_closure (.inl ⟨c,rfl⟩),fun u=>⟨(m u).2,fun v=>by
   rw[(m u).1,MvPolynomial.pderiv_X];by_cases h:v=u
   · subst h;rw[Pi.single_eq_same,if_pos rfl,map_one]
   · rw[Pi.single_eq_of_ne h,if_neg h,map_zero]⟩,
  fun j N _ y=>by
   let _:=Classical.propDecidable
   let d:=o (j,N);let w:=(m (j,N)).2;have E:d 1=0:=by simpa using w 1 1
   let L:Subfield k:=
    {carrier:={x | d x=0},zero_mem':=d.map_zero,one_mem':=E,
     mul_mem':=fun {a b} u v=>(w a b).trans (by rw[u,v,mul_zero,mul_zero,add_zero]),
     add_mem':=fun u v=>(d.map_add _ _).trans (by rw[u,v,add_zero]),
     neg_mem':=fun u=>(d.map_neg _).trans (neg_eq_zero.mpr u),
     inv_mem':=fun {a} u=>if A:a=0 then by simp[A] else mul_left_cancel₀ A (by
      have t:=w a a⁻¹;rw[mul_inv_cancel₀ A,E,u,mul_zero,add_zero] at t;exact t.symm.trans (mul_zero
       a).symm)}
   exact(Subfield.closure_le (t:=L).mpr
    (Set.union_subset (by
     rintro _ ⟨x,rfl⟩;exact(sB_y d w x p).trans (by rw[CharP.cast_eq_zero k p,zero_mul,zero_mul]))
     (by
      rintro _ ⟨i,n,B,rfl⟩;change d _=0;rw[(m _).1,MvPolynomial.pderiv_X,
      Pi.single_eq_of_ne fun z=>B.ne (Prod.mk.inj z).2,map_zero]))) y⟩
 have G:∀ q:P,∃ N,s q∈g N:=fun q=>by
  induction q using MvPolynomial.induction_on with
  | C a=>obtain⟨z,rfl⟩:=sA_ac _ a;exact⟨0,by
    change s (MvPolynomial.C (z:r))∈_;rw[map_intCast,map_intCast];exact intCast_mem _ z⟩
  | add _ _ u v=>
    rcases u with⟨a,u⟩;rcases v with⟨b,v⟩
    exact⟨max a b,by
     rw[map_add];exact(g _).add_mem (l (le_max_left _ _) u) (l (le_max_right _ _) v)⟩
  | mul_X _ v u=>rcases u with⟨a,u⟩;exact⟨max a (v.2+1),by
   rw[map_mul];exact(g _).mul_mem (l (le_max_left _ _) u) (Subfield.subset_closure (.inr ⟨v.1,v.2,by
    omega,rfl⟩))⟩
 obtain⟨⟨a,b⟩,y⟩:=mk'_surjective (nonZeroDivisors P) c;change mk' k a b=c at y
 obtain⟨u,H⟩:=G a;obtain⟨v,I⟩:=G b.1;rw[←y,(eq_mul_inv_iff_mul_eq₀ (sB_m b.2)).mpr (mk'_spec k a b)]
 exact⟨max u v,(g _).mul_mem (l (le_max_left _ _) H) ((g _).inv_mem (l (le_max_right _ _) I))⟩
private lemma sB_ad (p e : ℕ) (s : p.Prime) :
 ∃(k:Type) (_:Field k) (_:CharP k⟦ℤ⟧ p) (K:Subfield k⟦ℤ⟧),
  (∀ m c,single m c∈K)∧Module.rank K k⟦ℤ⟧=(p^e:Cardinal.{0}):=by
 obtain⟨k,_,_,r,J,F,o,y,D,q,B⟩:=sB_9 p e s;have _:=sB_t (HahnSeries.C:k→+*k⟦ℤ⟧) C_injective p
 obtain⟨t,l⟩:∃ t:Subfield k⟦ℤ⟧,∀{g},g∈t↔∃ N,∀ m,g.coeff m∈r N:=⟨⨆ N:ℕ,sB_I (r N),
  fun {_}=>(Subfield.mem_iSup_of_directed (S:=fun N=>sB_I (r N)) fun a b=>⟨max a b,
   fun _ h=>(sB_w _).mpr fun m=>o (le_max_left _ _) ((sB_w _).mp h m),
   fun _ h=>(sB_w _).mpr fun m=>o (le_max_right _ _) ((sB_w _).mp h m)⟩).trans
   (exists_congr fun(N:ℕ)=>sB_w (r N))⟩
 let f:Fin e→ k⟦ℤ⟧:=fun j=>⟨fun m=>if 0≤ m then J (j,m.toNat) else 0,
  sB_W.mono fun _ h=>not_lt.mp fun c=>mem_support.mp h (if_neg c.not_ge)⟩
 obtain⟨K,w,E⟩:=sB_aj s t (fun u=>l.mpr ⟨0,fun m=>let ⟨c,hc⟩:=sB_4 s u m;hc▸D c⟩) f
  (Fintype.linearIndependent_iff.mpr fun a I=>by
   choose H x using fun u=>l.mp (a u).2;let N:=sup univ H
   exact fun u=>sA_A (sB_T s (single_ne_zero (one_ne_zero (α:=k)) (a:=(N:ℤ)))
    (fun j=>sB_u (F (j,N))) (fun j=>sB_5 _ (q (j,N)).1) f
    (fun j i=>sB_k fun m=>by
     change F (j,N) (if 0≤ m then _ else 0)=_;by_cases G:0≤ m
     · rw[if_pos G,(q _).2];by_cases A:i=j∧m=N
       · rcases A with⟨rfl,rfl⟩;rw[if_pos (by simp),if_pos rfl,coeff_single_same]
       · rw[if_neg fun z=>A ⟨(Prod.mk.inj z).1,by have:=(Prod.mk.inj z).2;omega⟩]
         by_cases h:i=j;· rw[if_pos h,coeff_single_of_ne fun v=>A ⟨h,v⟩]
         rw[if_neg h];rfl
     · rw[if_neg G,map_zero];split_ifs<;>simp[show m≠N by omega])
    (fun b=>(a b).1) (fun j b=>sB_k fun m=>B j N (o (le_sup (mem_univ b)) (x b m))) I u))
 exact⟨k,inferInstance,inferInstance,K,fun m c=>let ⟨N,hN⟩:=y c
  w (l.mpr ⟨N,fun n=>by rw[coeff_single];split_ifs;exacts [hN,(r N).zero_mem]⟩),E⟩
private lemma sB_V (p e : ℕ) (c : p.Prime) :
 ∃(A:Type) (_:CommRing A) (_:IsDomain A) (_:IsLocalRing A),
  IsDiscreteValuationRing A∧CharP A p∧completionDegree A=(p^e:Cardinal.{0}):=by
 obtain⟨k,_,_,K,g,a⟩:=sB_ad p e c;obtain⟨d,b⟩:=sB_ah K g
 exact⟨sB_i K,inferInstance,inferInstance,d.toIsLocalRing,d,
  ⟨fun n=>by rw[←Subring.coe_eq_zero_iff,Subring.coe_natCast,CharP.cast_eq_zero_iff k⟦ℤ⟧ p]⟩,b.trans
   a⟩
end
section
open CategoryTheory Limits HomologicalComplex LinearMap Submodule Function Finset
open ModuleCat IsLocalRing IsDiscreteValuationRing Algebra IsLocalization
variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
private noncomputable def sB_d {R : Type u} [CommRing R] [IsDomain R]:=fracToModSelf R
private lemma sB_M {w : A} (h : Irreducible w) (b : sB_d (algebraMap A (FractionRing A) w)⁻¹ = 0)
 :False:=
 let ⟨a,ha⟩:=(sA_W _).mp b
 h.not_isUnit (isUnit_iff_exists_inv.mpr ⟨a,IsFractionRing.injective A (FractionRing A) (by
  rw[map_mul,map_one];change _*Algebra.linearMap A _ a=_
  rw[ha,mul_inv_cancel₀ (pow_one w▸sB_j h 1)])⟩)
private lemma sB_z {w : A} (h : Irreducible w) (x : FractionRing A) :
 ∃(n:ℕ) (a:A),x=a•(algebraMap A (FractionRing A) (w^n))⁻¹:=by
 obtain⟨⟨a,s⟩,rfl⟩:=mk'_surjective (nonZeroDivisors A) x
 obtain⟨n,u,b⟩:=eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero s.2) h
 refine⟨n,a*(u⁻¹:Aˣ).1,mul_right_cancel₀ (sB_m s.2) ((mk'_spec _ a s).trans ?_)⟩
 rw[sB_e,b,map_mul,map_mul,mul_assoc,mul_assoc,
  mul_left_comm _ (algebraMap A _ u.1),inv_mul_cancel₀ (sB_j h
   n),mul_one,←map_mul,u.inv_mul,map_one,mul_one]
private lemma sB_n {w : A} (h : Irreducible w) (n : ℕ) {a : A} :
 (sA_s a:A⧸(maximalIdeal A^n•⊤:Submodule A A))=0↔w^n∣a:=
 (sA_W (maximalIdeal A^n•⊤)).trans (by
  rw[Ideal.smul_eq_mul,Ideal.mul_top,
  show maximalIdeal A=Ideal.span {w} from (irreducible_iff_uniformizer w).mp
   h,Ideal.span_singleton_pow,Ideal.mem_span_singleton])
private lemma sB_A {w : A} (h : Irreducible w) (n : ℕ) (y : AdicCompletion (maximalIdeal A) A) :
 y.1 n=0↔∃ z,y=algebraMap A _ (w^n)*z:=
 ⟨fun l=>by
  choose c b using fun k=>show ∃ c,sA_s (w^n*c)=y.1 (k+n) by
   obtain⟨a,g⟩:=sA_M _ (y.1 (k+n))
   obtain⟨c,rfl⟩:=(sB_n h n).mp (by rwa[←y.2 (Nat.le_add_left n k),←g] at l);exact⟨c,g⟩
  refine⟨⟨fun k=>sA_s (c k),fun {i j} e=>sub_eq_zero.mp ((sB_n h i).mpr ?_)⟩,
   AdicCompletion.ext fun k=>by rw[←y.2 (Nat.le_add_right k n),←b k];rfl⟩
  refine(mul_dvd_mul_iff_left (pow_ne_zero n h.ne_zero)).mp ((mul_comm (w^i) (w^n)▸pow_add w i
   n▸(sB_n h (i+n)).mp ?_))
  rw[mul_sub];change sA_s _-sA_s _=(0:A⧸(maximalIdeal A^(i+n)•⊤:Submodule A A))
  rw[b i,←y.2 (Nat.add_le_add_right e n),←b j];exact sub_self _,
  fun⟨z,hz⟩=>by
   obtain⟨c,b⟩:=sA_M _ (z.1 n);rw[hz];change sA_s _*z.1 n=0;rw[←b];exact(sB_n h n).mpr ⟨c,rfl⟩⟩
private lemma sB_Q (s : nonZeroDivisors A) {y : AdicCompletion (maximalIdeal A) A} (h : algebraMap A
 _ s.1 * y = 0) :y=0:=by
 obtain⟨w,b⟩:=exists_irreducible A
 obtain⟨n,u,e⟩:=eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero s.2) b
 have g:algebraMap A _ (w^n)*y=0:=by
  have:=congrArg (algebraMap A (AdicCompletion (maximalIdeal A) A) (u⁻¹:Aˣ).1* ·) h
  rwa[mul_zero,←mul_assoc,←map_mul,e,←mul_assoc,u.inv_mul,one_mul] at this
 refine AdicCompletion.ext fun k=>?_;obtain⟨a,c⟩:=sA_M _ (y.1 (k+n))
 rw[←y.2 (Nat.le_add_right k n),←c];refine(sB_n b k).mpr ((mul_dvd_mul_iff_left (pow_ne_zero n
  b.ne_zero)).mp ?_)
 rw[mul_comm,←pow_add,←sB_n b]
 exact(show sA_s (w^n)*sA_s a=(algebraMap A _ (w^n)*y).1 (k+n) by rw[c];rfl).trans (by rw[g];rfl)
private lemma sB_P :Injective (algebraMap (AdicCompletion (maximalIdeal A) A) (Localization (sB_c
 A))):=
 (injective_iff_map_eq_zero _).mpr fun _ h=>
  let ⟨⟨_,s,hs,e⟩,h0⟩:=(IsLocalization.map_eq_zero_iff (sB_c A) _ _).mp h;sB_Q ⟨s,hs⟩ (e▸h0)
private lemma sB_S {x : FractionRing A} {y : AdicCompletion (maximalIdeal A) A} (g : sB_a x =
 algebraMap _ _ y) :∃ a:A,x=algebraMap A _ a∧y=algebraMap A _ a:=by
 obtain⟨w,c⟩:=exists_irreducible A;obtain⟨n,a,rfl⟩:=sB_z c x
 have t:=congrArg (· *sB_a (algebraMap A _ (w^n))) g
 rw[sB_e,map_mul,mul_assoc,←map_mul,inv_mul_cancel₀ (sB_j c n),
  map_one,mul_one,sB_h,sB_h,←map_mul,mul_comm y] at t
 have e:=sB_P t;obtain⟨b,rfl⟩:=(sB_n c n).mp ((congrArg (·.1 n) e).trans ((sB_A c n _).mpr ⟨y,rfl⟩))
 exact⟨b,by
  rw[sB_e,map_mul,mul_right_comm,mul_inv_cancel₀ (sB_j c n),one_mul],
  sub_eq_zero.mp (sB_Q ⟨w^n,mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n c.ne_zero)⟩
   (by rw[mul_sub,←map_mul,e,sub_self]))⟩
private lemma sB_l (g : Localization (sB_c A)) :
 ∃ x y,g=sB_a x+algebraMap (AdicCompletion (maximalIdeal A) A) _ y:=by
 obtain⟨w,c⟩:=exists_irreducible A;obtain⟨⟨z,_,s,hs,rfl⟩,rfl⟩:=mk'_surjective (sB_c A) g
 obtain⟨n,u,b⟩:=eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hs) c
 let e:=algebraMap A _ (u⁻¹:Aˣ).1*z;obtain⟨a,h⟩:=sA_M _ (e.1 n)
 obtain⟨v,i⟩:=(sB_A c n (e-algebraMap A _ a)).mp (sub_eq_zero.mpr h.symm)
 refine⟨algebraMap A _ a*(algebraMap A _ (w^n))⁻¹,v,mk'_eq_iff_eq_mul.mpr ?_⟩
 change _=_*algebraMap _ _ (algebraMap A _ s)
 rw[add_mul,←sB_h s,←map_mul,show algebraMap A _ a*(algebraMap A _ (w^n))⁻¹*algebraMap A _ s=
  algebraMap A _ (a*u.1) by
   rw[b,map_mul,mul_assoc,
   mul_left_comm _ (algebraMap A _ u.1),inv_mul_cancel₀ (sB_j c n),mul_one,map_mul],
  sB_h,sB_h,←map_mul,←map_add]
 refine congrArg (algebraMap _ _) ?_
 have:=congrArg (algebraMap A (AdicCompletion (maximalIdeal A) A) u.1* ·) (eq_add_of_sub_eq i)
 dsimp only[e] at this;rw[←mul_assoc,←map_mul,u.mul_inv,map_one,one_mul,mul_add] at this
 rw[this,b,map_mul,map_mul];ring
private lemma sB_H {x : FractionRing A} {y : AdicCompletion (maximalIdeal A) A} (h : sB_a x =
 algebraMap _ _ y) :sB_d x=0:=
 let ⟨a,ha,_⟩:=sB_S h;(sA_W _).mpr ⟨a,ha.symm⟩
private noncomputable def sB_f :
 Localization (sB_c A)→ₗ[A] FractionRing A⧸range (Algebra.linearMap A (FractionRing A)) where
 toFun z:=sB_d (sB_l z).choose
 map_add' u v:=by
  let p:=fun z:Localization (sB_c A)=>(sB_l z).choose_spec;rw[←map_add,←sub_eq_zero,←map_sub]
  exact sB_H (y:=(p u).choose+(p v).choose-(p (u+v)).choose)
   (by simp only[map_sub,map_add];linear_combination -(p (u+v)).choose_spec+(p u).choose_spec+(p
    v).choose_spec)
 map_smul' r u:=by
  let p:=fun z:Localization (sB_c A)=>(sB_l z).choose_spec;let a:=algebraMap A (FractionRing A) r
  have e:r•u=sB_a a*u:=by rw[sB_h,sB_e];rfl
  have b:=(p u).choose_spec;have c:=(p (r•u)).choose_spec
  change sB_d _=r•sB_d _;rw[←map_smul,←sub_eq_zero,←map_sub,show r•(sB_l u).choose=a*_ from sB_e _
   _]
  exact sB_H (y:=algebraMap A _ r*(p u).choose-(p (r•u)).choose)
   (by simp only[a,map_sub,map_mul,←sB_h];linear_combination -c+e+sB_a a*b)
private lemma sB_C (x : FractionRing A) (y : AdicCompletion (maximalIdeal A) A) :
 sB_f (sB_a x+algebraMap _ _ y)=sB_d x:=by
 have h:=(sB_l (sB_a x+algebraMap _ _ y)).choose_spec.choose_spec
 exact sub_eq_zero.mp (((sB_d (R:=A)).map_sub _ _).symm.trans (sB_H (y:=y-(sB_l
  _).choose_spec.choose)
  (by simp only[map_sub];linear_combination -h)))
private lemma sB_B {z : Localization (sB_c A)} :
 sB_f z=0↔∃ y:AdicCompletion (maximalIdeal A) A,z=algebraMap _ _ y:=
 ⟨fun h=>by
  obtain⟨x,y,rfl⟩:=sB_l z;obtain⟨a,rfl⟩:=(sA_W _).mp ((sB_C x y).symm.trans h)
  exact⟨algebraMap A _ a+y,by rw[map_add];exact congrArg (· +_) (sB_h a)⟩,
  fun⟨y,hy⟩=>by rw[hy,←zero_add (algebraMap _ _ y),←(sB_a (R:=A)).map_zero,sB_C,map_zero]⟩
private noncomputable def sB_b :
 Localization (sB_c A)≃ₗ[A] (FractionRing A→ₗ[A] FractionRing A⧸range (Algebra.linearMap A
  (FractionRing A))):=by
 let K:=FractionRing A;let f:Localization (sB_c A)→ₗ[A] (K→ₗ[A] K⧸range (Algebra.linearMap A K)):=
  ⟨⟨fun a=>⟨⟨fun x=>sB_f (a*sB_a x),fun x y=>by rw[map_add,mul_add,map_add]⟩,fun r x=>by
   change sB_f (a*sB_a (r•x))=r•sB_f _
   rw[sB_e,(sB_a (R:=A)).map_mul,mul_left_comm,←sB_f.map_smul,sB_h,sB_e];rfl⟩,
   fun a b=>sA_K fun x=>by change sB_f ((a+b)*sB_a x)=sB_f _+sB_f _;rw[add_mul,map_add]⟩,
   fun r a=>sA_K fun x=>by change sB_f (r•a*sB_a x)=r•sB_f _;rw[smul_mul_assoc,map_smul]⟩
 refine sA_N f ⟨(sA_ab f).mpr fun a h=>?_,fun g=>?_⟩
 · obtain⟨w,k⟩:=exists_irreducible A;obtain⟨y,rfl⟩:=sB_B.mp (by simpa[f] using sA_y h 1)
   suffices y=0 by rw[this,map_zero]
   refine AdicCompletion.ext fun n=>(sB_A k n y).mpr ?_
   obtain⟨z,J⟩:=sB_B.mp (sA_y h (algebraMap A K (w^n))⁻¹)
   refine⟨z,sB_P ?_⟩;have t:=congrArg (· *sB_a (algebraMap A K (w^n))) J
   change algebraMap _ _ y*_*_=_ at t
   rwa[mul_assoc,←map_mul,inv_mul_cancel₀ (sB_j k n),map_one,mul_one,sB_h,←map_mul,mul_comm z] at t
 · obtain⟨w,k⟩:=exists_irreducible A;let p:ℕ→K:=fun n=>(algebraMap A K (w^n))⁻¹
   have e:∀ n,algebraMap A K (w^n)*p n=1:=fun n=>mul_inv_cancel₀ (sB_j k n)
   have B:∀ n,w^n•p n=1:=fun n=>(sB_e _ _).trans (e n)
   obtain⟨m,a,E⟩:=sB_z k (sA_M _ (g 1)).choose;let o:=w^m•g;have s:o 1=0:=by
    change w^m•g 1=0;rw[←(sA_M _ (g 1)).choose_spec]
    refine((sB_d (R:=A)).map_smul _ _).symm.trans ?_;rw[E,smul_comm,B]
    exact(sA_W _).mpr ⟨a,by rw[sB_e,mul_one];rfl⟩
   choose c q using fun n=>show ∃ b:A,o (p n)=sB_d (b•p n) by
    obtain⟨x,D⟩:=sA_M _ (o (p n))
    obtain⟨b,F⟩:=(sA_W _).mp (((sB_d (R:=A)).map_smul (w^n) x).trans (by
     change _•sA_s x=0;rw[D,←map_smul,B,s]))
    exact⟨b,D.symm.trans (congrArg sB_d (mul_left_cancel₀ (sB_j k n)
     (by rw[sB_e b,mul_left_comm,e,mul_one,←sB_e];exact F.symm)))⟩
   have u:∀{i j},i≤ j→ w^(j-i)•p j=p i:=fun {i j} l=>mul_left_cancel₀ (sB_j k i)
    (by rw[sB_e,←mul_assoc,←map_mul,←pow_add,Nat.add_sub_of_le l,e,e])
   let y:AdicCompletion (maximalIdeal A) A:=⟨fun n=>sA_s (c n),fun {i j} l=>sub_eq_zero.mp ((sB_n k
    i).mpr (by
    obtain⟨d,G⟩:=(sA_W _).mp (show sB_d ((c j-c i)•p i)=0 by
     rw[sub_smul,map_sub,←q i,←u l,smul_comm,map_smul,←q j,←map_smul,sub_self])
    exact⟨d,IsFractionRing.injective A K (by
     have t:=congrArg (algebraMap A K (w^i)* ·) G;change _*algebraMap A K d=_ at t
     rw[sB_e,mul_left_comm,e,mul_one,←map_mul] at t;exact t.symm)⟩))⟩
   have I:f (algebraMap _ _ y)=o:=sA_K fun x=>by
    obtain⟨n,b,rfl⟩:=sB_z k x;rw[map_smul,map_smul];congr 1
    obtain⟨v,H⟩:=(sB_A k n (y-algebraMap A _ (c n))).mp (sub_self (y.1 n))
    change sB_f (_*sB_a (p n))=_;rw[q n,eq_add_of_sub_eq H,map_add,add_mul,map_mul,
     mul_right_comm _ _ (sB_a _),←sB_h,←sB_h,←map_mul,←map_mul,e,
     map_one,one_mul,←sB_e,add_comm,sB_C]
   refine⟨algebraMap _ _ y*sB_a (p m),sA_K fun x=>?_⟩
   change sB_f (_*_*_)=_;rw[mul_assoc,←map_mul]
   exact(sA_y I (p m*x)).trans (by
    change w^m•g _=_;rw[←map_smul,sB_e,mul_inv_cancel_left₀ (sB_j k m)])
private lemma sB_o (y x : FractionRing A) :sB_b (sB_a y) x=sB_d (y*x):=by
 change sB_f (sB_a y*sB_a x)=_
 rw[←map_mul,←add_zero (sB_a _),←(algebraMap (AdicCompletion (maximalIdeal A) A) _).map_zero,sB_C]
private lemma sB_O {R M N : Type u} [CommRing R] [IsDomain R] [AddCommGroup M] [AddCommGroup N]
 [Module R M] [Module R N] [Module (FractionRing R) M] [Module (FractionRing R) N] [IsScalarTower R
 (FractionRing R) M] [IsScalarTower R (FractionRing R) N] (f : M →ₗ[R] N) (x : FractionRing R) (m :
 M) :f (x•m)=x•f m:=by
 obtain⟨⟨a,s⟩,rfl⟩:=mk'_surjective (nonZeroDivisors R) x;refine(smul_right_inj (sB_m s.2)).mp ?_
 rw[algebraMap_smul,←map_smul,←algebraMap_smul (FractionRing R),smul_smul,
  mk'_spec',algebraMap_smul,map_smul,←smul_assoc,smul_eq_mul,mk'_spec',algebraMap_smul]
private lemma sB_q {R : Type u} [CommRing R] [IsDomain R] (w : FractionRing R →ₗ[R] FractionRing R)
 (x : FractionRing R) :w x=w 1*x:=by
 simpa[mul_comm] using sB_O w x 1
private lemma sB_R {d : ℕ} (q : completionDegree A = (d : Cardinal.{u})) :
 ∃(o:Localization (sB_c A)→ₗ[A] FractionRing A)
  (c:Localization (sB_c A)→ₗ[A] Fin (d-1)→FractionRing A) (b:Fin (d-1)→Localization (sB_c A)),
  (∀ x,o (sB_a x)=x)∧(∀ x,c (sB_a x)=0)∧
  (∀ i x,c (sB_a x*b i)=Pi.single i x)∧
  ∀ z,z=sB_a (o z)+∑ i,sB_a (c z i)*b i:=by
 let K:=FractionRing A;let C:=Localization (sB_c A);let _:=Classical.decEq C
 let _:Algebra K C:=(sB_a (R:=A)).toAlgebra;let _:Module K C:=Algebra.toModule
 have _:IsScalarTower A K C:=.of_algebraMap_eq fun a=>(sB_h a).symm
 have _:Nontrivial C:=⟨⟨0,1,fun h=>let ⟨w,hw⟩:=exists_irreducible A;sB_M hw (by
  rw[←one_mul _⁻¹,←sB_o 1,show sB_a 1=0 from (sB_a (R:=A)).map_one.trans h.symm,map_zero];rfl)⟩⟩
 have l:LinearIndependent K ((↑):({(1:C)}:Set C)→C):=
  .of_subsingleton (⟨1,rfl⟩:({(1:C)}:Set C)) one_ne_zero
 let B:=Module.Basis.extend l
 let s:Set C:=(fun {t:Set C} (_:Module.Basis t K C)=>t) B;let _:=Classical.decEq s
 have m:∀ x:s,B x=x.1:=congrFun (Module.Basis.coe_extend l)
 let g:s:=⟨1,Module.Basis.subset_extend l rfl⟩
 have k:Cardinal.mk s=(d:Cardinal.{u}):=B.mk_eq_rank''.trans q
 have _:Finite s:=Cardinal.lt_aleph0_iff_finite.mp (k▸Cardinal.natCast_lt_aleph0)
 let _:Fintype s:=Fintype.ofFinite s
 obtain⟨e⟩:Nonempty (Fin (d-1) ≃ {x:s//x.1≠1}):=⟨(Fintype.equivFinOfCardEq (by
  have p:Fintype.card s=d:=Nat.cast_inj.mp (Cardinal.mk_fintype s▸k)
  have:=Fintype.card_subtype_compl fun x:s=>x.1=1
  rw[@Fintype.card_unique {x:s//x.1=1} ⟨⟨g,rfl⟩,fun⟨_,h⟩=>sA_A (sA_A h)⟩ _,p] at this;omega)).symm⟩
 have n:∀(x:K) (u v:s),B.repr (sB_a x*u.1) v=(Finsupp.single u x:s→₀K) v:=fun x u v=>by
  rw[show sB_a x*u.1=x•B u from congrArg _ (m u).symm,map_smul,B.repr_self,
   Finsupp.smul_single,smul_eq_mul,mul_one]
 refine⟨(B.coord g).restrictScalars A,pi fun i=>(B.coord (e i).1).restrictScalars A,fun i=>(e
  i).1.1,
  fun x=>by
   change B.repr (sB_a x) g=x;rw[show sB_a x=sB_a x*g.1 from (mul_one
   _).symm,n,Finsupp.single_eq_same],
  fun x=>funext fun i=>(mul_one (sB_a x)▸n x g (e i).1).trans
   (Finsupp.single_eq_of_ne fun z=>(e i).2 (congrArg Subtype.val z)),
  fun i x=>funext fun j=>(n x (e i).1 (e j).1).trans (by
   by_cases h:j=i;· subst h;simp
   rw[Pi.single_eq_of_ne (M:=fun _=>K) h];exact Finsupp.single_eq_of_ne fun z=>h (e.injective (sA_A
    z))),
  fun z=>by
   have t:=(B.sum_repr z).symm;rw[←add_sum_erase _ _ (mem_univ g)] at t
   refine t.trans (congrArg₂ (· + ·) (by rw[m];exact mul_one (sB_a (B.repr z g))) ?_)
   rw[←sum_attach (univ.erase g) fun x=>B.repr z x•B x]
   exact Fintype.sum_equiv ⟨fun x=>e.symm ⟨x.1,fun h=>ne_of_mem_erase x.2 (sA_A h)⟩,
    fun i=>⟨(e i).1,mem_erase.mpr ⟨fun h=>(e i).2 (congrArg Subtype.val h),mem_univ _⟩⟩,
    fun _=>by simp,fun _=>by simp⟩ _ _ fun x=>by
     simp only[LinearMap.pi_apply,LinearMap.coe_restrictScalars,Equiv.coe_fn_mk,
      Equiv.apply_symm_apply]
     exact congrArg (sB_a _* ·) (m x.1)⟩
private lemma sB_x {E : Type u} [AddCommGroup E] [Module A E] (h : ∀ a : A, a ≠ 0 → ∀ y : E, ∃ z, a
 • z = y) :Module.Injective A E:=
 Module.Baer.injective fun I g=>by
  obtain⟨a,rfl⟩:=IsPrincipalIdealRing.principal I
  by_cases c:a=0;· subst c;exact⟨0,fun x b=>by
   obtain⟨r,e⟩:=Ideal.mem_span_singleton.mp b
   exact((congrArg g (sA_A (e.trans (zero_mul r)))).trans g.map_zero).symm⟩
  obtain⟨z,i⟩:=h a c (g ⟨a,Ideal.mem_span_singleton_self a⟩)
  exact⟨toSpanSingleton A E z,fun x b=>by
   obtain⟨r,rfl⟩:=Ideal.mem_span_singleton.mp b
   exact((congrArg (· •z) (mul_comm a r)).trans ((mul_smul r a z).trans (congrArg (r• ·) i))).trans
    ((g.map_smul r _).symm.trans (congrArg g (sA_A (mul_comm r a))))⟩
private lemma sB_D {E : Type u} [AddCommGroup E] [Module A E] (h : Module.Injective A E) (S :
 Submodule A E) :Module.Injective A (E⧸S):=sB_x fun w b q=>by
 obtain⟨y,rfl⟩:=sA_M S q
 obtain⟨l,a⟩:=h.out (toSpanSingleton A A w) (fun _ _=>mul_right_cancel₀ b) (toSpanSingleton A E y)
 exact⟨S.mkQ (l 1),by rw[←map_smul,←map_smul];exact congrArg S.mkQ (by simpa[mul_comm] using a 1)⟩
private def sB_v {R : Type u} [CommRing R] (X : CochainComplex (ModuleCat R) ℤ) {i j : ℤ} (h : i =
 j) :X.X i≃ₗ[R] X.X j:=
 ⟨degreeCast X h,degreeCast X h.symm,sA_k X h h.symm,sA_k X h.symm h⟩
private lemma sB_G {R : Type u} [CommRing R] [IsDomain R] {n : ℤ} (a : n ≠ 0) (b : n ≠ 1) :
 IsZero ((dedekindInjRes R).X n):=
 (by
  rintro _ rfl;rw[if_neg a,if_neg b,sA_az];exact fun _=>rfl:
  ∀ X:ModuleCat R,X=(if n=0 then _ else if n=1 then _ else of R PUnit)→IsZero X) _ rfl
private lemma sB_g {R : Type u} [CommRing R] [IsDomain R] {n : ℤ} (a : n ≠ 0) (b : n ≠ 1) (x :
 (dedekindInjRes R).X n) :x=0:=sA_z (sB_G a b) x
private lemma sB_r {R : Type u} [CommRing R] [IsDomain R] {a b : ℤ} (c : a = 0) (e : b = 1) (v :
 (dedekindInjRes R).X a) :degreeCast (dedekindInjRes R) e (((dedekindInjRes R).d a b).hom v)=
 sB_d (R:=R) (degreeCast (dedekindInjRes R) c v):=by subst c;subst e;rfl
private lemma sB_J :sA_ai (dedekindInjRes A):=
 have e:Module.Injective A (FractionRing A):=sB_x fun a h y=>
  ⟨(algebraMap A _ a)⁻¹*y,by
   rw[sB_e,mul_inv_cancel_left₀ (sB_m (mem_nonZeroDivisors_of_ne_zero h))]⟩
 ⟨⟨0,1,fun n _=>sB_G (by omega) (by omega)⟩,fun n=>if b:n=0 then b▸e else if c:n=1 then c▸sB_D e _
  else sB_x fun _ _ y=>⟨0,(smul_zero _).trans (sB_g b c y).symm⟩⟩
private lemma sB_X {d : ℕ} (r : ℕ) (k : ℤ) {W : Type u} [AddCommGroup W] [Module A W] (H : W ≃ₗ[A]
 (Fin r → FractionRing A)) {E : Localization (sB_c A) →ₗ[A] FractionRing A} {c : Localization (sB_c
 A) →ₗ[A] Fin (d - 1) → FractionRing A} {b : Fin (d - 1) → Localization (sB_c A)} (N : ∀ x, c (sB_a
 x) = 0) (O : ∀ i x, c (sB_a x * b i) = Pi.single i x) (P : ∀ z, z = sB_a (E z) + ∑ i, sB_a (c z i)
 * b i) :
 let C:=sA_b (sA_f A W k) (dedekindInjRes A)
 (∀ n,n≠1-k→ sA_g C n)∧∃ eq:(sA_d C (1-k)⧸sA_e C (1-k))≃ₗ[A] (Fin r→Fin (d-1)→FractionRing A),
  ∀ f D i,eq (sA_m C (1-k) f D) i=c (sB_b.symm (degreeCast (dedekindInjRes A) (add_sub_cancel k
   1)∘ₗf k∘ₗ
   ((sA_Z A W k).trans H).symm.toLinearMap∘ₗsingle A (fun _=>FractionRing A) i)):=by
 intro C;let K:=FractionRing A;let l:=dedekindInjRes A;let S:=sA_f A W k;let e:=(sA_Z A W k).trans H
 let B:∀{m},m=0→ l.X m→ₗ[A] K:=degreeCast l
 let o:∀{m},m=1→ l.X m→ₗ[A] K⧸range (Algebra.linearMap A K):=degreeCast l
 let y:Fin r→K→ₗ[A] Fin r→K:=single A fun _=>K
 let J:C.X (1-k)→ₗ[A] Fin r→Fin (d-1)→K:=pi fun i=>c∘ₗsB_b.symm.toLinearMap∘ₗ
  ⟨⟨fun f=>o (add_sub_cancel k 1)∘ₗf k∘ₗe.symm.toLinearMap∘ₗy i,
   fun u v=>sA_K fun _=>map_add (o _) (u k _) (v k _)⟩,
   fun a u=>sA_K fun _=>map_smul (o _) a (u k _)⟩
 refine⟨fun n V f D=>⟨0,(map_zero _).trans (sA_j fun p z=>Eq.symm ?_)⟩,
  sA_N (liftQ _ (J∘ₗ(sA_d C (1-k)).subtype) ?_) ⟨(sA_ab _).mpr fun q T=>?_,fun g=>?_⟩,fun _ _
   _=>rfl⟩
 · by_cases s:p=k
   · subst s;by_cases L:n=-p
     · subst L;rw[←e.symm_apply_apply z,←univ_sum_single (e z),map_sum,map_sum]
       refine sum_eq_zero fun i _=>(sB_v l (add_neg_cancel p)).injective (by
        rw[map_zero];let w:K→ₗ[A] K:=B (add_neg_cancel p)∘ₗf p∘ₗe.symm.toLinearMap∘ₗy i
        refine by_contra fun hx:w (e z i)≠0=>let ⟨q0,hq0⟩:=exists_irreducible A;sB_M hq0 ?_
        let x:=((algebraMap A K q0)⁻¹*(w (e z i))⁻¹)•e z i;let u:=e.symm (y i x)
        have t:=congrArg (o (by omega:p+(-p+1)=1))
         ((sA_v S l rfl f p u).symm.trans (show ((C.d (-p) (-p+1)).hom f) p u=0 by rw[D];rfl))
        rw[sA_aH,map_zero,map_zero,smul_zero,sub_zero,map_zero] at t
        have U:sB_d (w x)=0:=(sB_r (add_neg_cancel p) _ _).symm.trans t
        rwa[sB_O,smul_eq_mul,mul_assoc,inv_mul_cancel₀ hx,mul_one] at U)
     · exact sB_g (by omega) (by omega) _
   · rw[sA_z (sA_8 W s) z];exact(f p).map_zero
 · rintro _ ⟨w,rfl⟩;refine funext fun i=>?_
   let I:=B (by omega)∘ₗw k∘ₗe.symm.toLinearMap∘ₗy i
   suffices o (add_sub_cancel k 1)∘ₗ((C.d (1-k-1) (1-k)).hom w) k∘ₗe.symm.toLinearMap∘ₗy i=
    sB_b (sB_a (I 1)) from (congrArg c ((congrArg _ this).trans (sB_b.symm_apply_apply _))).trans (N
     _)
   refine sA_K fun x=>?_;rw[sB_o];change o _ (((C.d _ _).hom w) k _)=_
   rw[sA_v S l (by omega) w k,sA_aH,map_zero,map_zero,smul_zero,sub_zero]
   exact(sB_r (by omega) _ _).trans (congrArg sB_d (sB_q I x))
 · obtain⟨f,D,rfl⟩:=sA_o C (1-k) q
   let a:=fun i=>sB_b.symm (o (add_sub_cancel k 1)∘ₗf k∘ₗe.symm.toLinearMap∘ₗy i)
   have R:∀ i,a i=sB_a (E (a i)):=fun i=>by
    have t:=P (a i);rw[show c (a i)=0 from congrFun T i] at t;simpa using t
   let G:(Fin r→K)→ₗ[A] K:=∑ i,mul A K (E (a i))∘ₗproj i
   refine(sA_r C (1-k) D).mpr ⟨fun p=>if s:p=k then
    degreeCast l (by omega:0=p+(1-k-1))∘ₗG∘ₗe.toLinearMap∘ₗdegreeCast S s else 0,sA_j fun p z=>?_⟩
   refine(sA_v S l (sA_h _ 1) _ p z).trans ?_;rw[sA_aH,map_zero,map_zero,smul_zero,sub_zero]
   by_cases s:p=k
   · subst s;refine(sB_v l (add_sub_cancel p 1)).injective ((sB_r (by omega) _ _).trans ?_)
     rw[dif_pos rfl];refine(congrArg sB_d (show B (by omega:p+(1-p-1)=0) (degreeCast l (by
      omega:0=p+(1-p-1)) (G (e (degreeCast S rfl z))))=G (e z) from sA_k l _ _ _)).trans ?_
     rw[LinearMap.sum_apply,map_sum]
     conv_rhs=>rw[←e.symm_apply_apply z,←univ_sum_single (e z),map_sum,map_sum,map_sum]
     exact sum_congr rfl fun i _=>by
      change sB_d (E (a i)*e z i)=_;rw[←sB_o,←R i,sB_b.apply_symm_apply];rfl
   · rw[dif_neg s,sA_z (sA_8 W s) z,map_zero,map_zero,map_zero]
 · let u:(Fin r→K)→ₗ[A] l.X 1:=∑ i,sB_b (∑ j,sB_a (g i j)*b j)∘ₗproj i
   let f:C.X (1-k):=fun p=>if s:p=k then
    degreeCast l (by omega)∘ₗu∘ₗe.toLinearMap∘ₗdegreeCast S s else 0
   refine⟨sA_m C (1-k) f (sA_j fun p z=>if s:p=k then s▸sB_g (by omega) (by omega) _
    else by rw[sA_v S l rfl,sA_aH,sA_z (sA_8 W s) z];simp),funext fun i=>?_⟩
   suffices o (add_sub_cancel k 1)∘ₗf k∘ₗe.symm.toLinearMap∘ₗy i=sB_b (∑ j,sB_a (g i j)*b j) from
    (congrArg c ((congrArg _ this).trans (sB_b.symm_apply_apply _))).trans
     (by rw[map_sum];ext j;simp[Finset.sum_apply,O,Pi.single_apply])
   refine sA_K fun x=>?_
   have F:f k (e.symm (y i x))=degreeCast l (by omega) (u (y i x)):=by
    dsimp only[f];rw[dif_pos rfl];exact congrArg (degreeCast l _) (congrArg u (e.apply_symm_apply
     _))
   change degreeCast l _ (f k (e.symm (y i x)))=_;rw[F,sA_k,sA_u];dsimp
    only[u];rw[LinearMap.sum_apply]
   exact(sum_eq_single i (fun _ _ h=>(congrArg (sB_b _) (Pi.single_eq_of_ne (M:=fun _=>K) h
    x)).trans (map_zero _))
    fun h=>absurd (mem_univ i) h).trans (congrArg (sB_b _) (Pi.single_eq_same (M:=fun _:Fin r=>K) i
     x))
private lemma sB_2 {d : ℕ} (n : 2 ≤ d) {k c : Type u} [AddCommGroup k] [AddCommGroup c] [Module A k]
 [Module A c] (f : k →ₗ[A] c) (g : k ≃ₗ[A] FractionRing A) (a : c ≃ₗ[A] (Fin (d - 1) → Fin (d - 1) →
 FractionRing A)) (l : ∀ z, a (f z) = fun i => Pi.single i (g z)) :
 Injective f∧Nonempty ((c⧸range f)≃ₗ[A] (Fin (d*(d-2))→FractionRing A)):=by
 let K:=FractionRing A;let M:=Fin (d-1)→Fin (d-1)→K;let b:Fin (d-1):=⟨0,by omega⟩
 let p:K→ₗ[K] M:=pi fun i=>single K (fun _=>K) i;have j:Injective p:=fun x y e=>by
  have t:=congrFun (congrFun e b) b;change (Pi.single b x:Fin _→K) b=(Pi.single b y:Fin _→K) b
   at t;simpa using t
 let S:=range p
 have r:∀ z,z∈range f↔a z∈S:=fun z=>⟨fun⟨w,h⟩=>⟨g w,h▸(l w).symm⟩,
  fun⟨x,h⟩=>⟨g.symm x,a.injective ((l _).trans ((congrArg _ (g.apply_symm_apply x)).trans h))⟩⟩
 have o:Module.finrank K (M⧸S)=d*(d-2):=by
  have:=S.finrank_quotient_add_finrank
  simp only[M,S,Module.finrank_pi_fintype,Module.finrank_self,sum_const,card_fin,
   smul_eq_mul,mul_one,finrank_range_of_inj j] at this
  zify [show 1≤ d by omega,n] at this ⊢;linarith
 exact⟨fun _ _ e=>g.injective (j ((l _).symm.trans ((congrArg a e).trans (l _)))),
  ⟨(sA_N (liftQ _ (S.mkQ.restrictScalars A∘ₗa.toLinearMap) fun z h=>(sA_W S).mpr ((r z).mp h))
   ⟨(sA_ab _).mpr fun q h=>by
    obtain⟨z,rfl⟩:=sA_M _ q;exact(sA_W _).mpr ((r z).mpr ((sA_W S).mp h)),
    fun q=>by
     obtain⟨m,rfl⟩:=sA_M S q;exact⟨sA_s (a.symm m),congrArg S.mkQ (a.apply_symm_apply m)⟩⟩).trans
   ((Module.finBasisOfFinrankEq K _ o).equivFun.restrictScalars A)⟩⟩
private lemma sB_ab {d : ℕ} {H : Localization (sB_c A) →ₗ[A] FractionRing A} {c : Localization (sB_c
 A) →ₗ[A] (Fin (d - 1) → FractionRing A)} {b : Fin (d - 1) → Localization (sB_c A)} (I : ∀ x, c
 (sB_a x) = 0) (J : ∀ i x, c (sB_a x * b i) = Pi.single i x) (L : ∀ z, z = sB_a (H z) + ∑ i, sB_a (c
 z i) * b i) :
 let K:=FractionRing A;let l:=dedekindInjRes A;let e:=sA_b (sA_f A K 0) l;let V:=Fin (d-1)→K
 ∃(_:(sA_d e 1⧸sA_e e 1)≃ₗ[A] V) (g:e⟶sA_f A V 1),(∀ n,n≠1→ sA_g e n)∧sA_i (sA_H g l)∧
  ∀ f:e.X 1,sA_Z A V 1 ((g.f 1).hom f)=
   c (sB_b.symm (degreeCast l (zero_add 1)∘ₗf 0∘ₗ(sA_Z A K 0).symm.toLinearMap)):=by
 let K:=FractionRing A;let l:=dedekindInjRes A;let e:=sA_b (sA_f A K 0) l
 let V:=Fin (d-1)→K;let y:=sA_Z A K 0;let o:=sA_Z A V 1
 let k:l.X (0+1)→ₗ[A] K⧸range (Algebra.linearMap A K):=degreeCast l (zero_add 1)
 let m:=LinearEquiv.funUnique (Fin 1) A K;obtain⟨w,E,p⟩:=sB_X 1 0 m.symm I J L
 let j:=E.trans (.funUnique (Fin 1) A V);let B:e.X 1→ₗ[A] V:=c∘ₗsB_b.symm.toLinearMap∘ₗ
  ⟨⟨fun f=>k∘ₗf 0∘ₗy.symm.toLinearMap,fun u v=>sA_K fun _=>map_add k (u 0 _) (v 0 _)⟩,
   fun a u=>sA_K fun _=>map_smul k a (u 0 _)⟩
 have r:∀ f s,j (sA_m e 1 f s)=B f:=fun f s=>(p f s 0).trans
  (congrArg (fun u=>c (sB_b.symm u)) (sA_K fun x=>congrArg (fun z=>k (f 0 z)) (y.injective
   ((congrArg (· 0) ((y.trans m.symm).apply_symm_apply (Pi.single 0 x))).trans (y.apply_symm_apply
    x).symm))))
 obtain⟨g,t⟩:∃ g:e⟶sA_f A V 1,∀ f,o ((g.f 1).hom f)=B f:=
  ⟨sA_T (fun n=>if h:n=1 then degreeCast _ h.symm∘ₗo.symm.toLinearMap∘ₗB∘ₗdegreeCast e h else 0) fun
   n x=>by
   rw[sA_aH];by_cases D:n=0
   · subst D;rw[dif_pos (zero_add 1)]
     have G:(e.d 1 (1+1)).hom (degreeCast e (zero_add 1) ((e.d 0 (0+1)).hom x))=0:=
      (sA_q e (zero_add 1) rfl _).trans ((congrArg _ (sA_V e 0 1 2 x)).trans (map_zero _))
     have F:B (degreeCast e (zero_add 1) ((e.d 0 (0+1)).hom x))=0:=
      (r _ G).symm.trans ((congrArg j ((sA_r e 1 G).mpr ⟨degreeCast e (sub_self 1).symm x,sA_q e _ _
       x⟩)).trans j.map_zero)
     exact(congrArg (fun v=>degreeCast (sA_f A V 1) (zero_add 1).symm (o.symm v)) F).trans (by
      rw[map_zero,map_zero])
   · rw[dif_neg (by omega)];rfl,
   fun f=>by
    change o ((if h:(1:ℤ)=1 then _ else 0:_→ₗ[A] _) f)=_;rw[dif_pos rfl];exact o.apply_symm_apply _⟩
 exact⟨j,g,fun n h=>w n (by omega),sA_6 (f:=g) (fun n=>by
  by_cases D:n=1
  · subst D;exact sA_bE (sA_bZ V 1).bijective (sB_s (fun q=>by
     obtain⟨f,s,rfl⟩:=sA_o e 1 q;exact(t f).trans (r f s).symm) j.bijective)
  exact sA_aE g (w n (by omega)) (sA_aU V D)) sB_J,t⟩
private lemma sB_ac {d : ℕ} {l : Localization (sB_c A) →ₗ[A] FractionRing A} {c : Localization (sB_c
 A) →ₗ[A] (Fin (d - 1) → FractionRing A)} {b : Fin (d - 1) → Localization (sB_c A)} (J : ∀ x, l
 (sB_a x) = x) (L : ∀ z, z = sB_a (l z) + ∑ i, sB_a (c z i) * b i) {g : sA_b (sA_f A (FractionRing
 A) 0) (dedekindInjRes A) ⟶ sA_f A (Fin (d - 1) → FractionRing A) 1} (E : ∀ f, sA_Z A _ 1 ((g.f
 1).hom f) = c (sB_b.symm (degreeCast _ (zero_add 1) ∘ₗ f 0 ∘ₗ (sA_Z A _ 0).symm.toLinearMap))) (x :
 FractionRing A) {w : (sA_b (sA_f A (Fin (d - 1) → FractionRing A) 1) (dedekindInjRes A)).X 0} (hw)
 (H : ∀ v, w 1 v = degreeCast (dedekindInjRes A) (add_zero 1).symm (∑ i, sB_b (sB_a x * b i) (sA_Z A
 _ 1 v i))) (G : ∀ v, w 0 v = 0) :
 sA_c (sA_H g _) 0 (sA_m _ 0 w hw)=sA_c (sA_F _ _) 0 ((sA_bZ _ 0).symm x):=by
 let K:=FractionRing A;let e:=dedekindInjRes A;let D:=sA_f A K 0;let k:=sA_b D e
 let DDK:=sA_b k e;let m:=sA_Z A K 0
 let j:e.X (0+1)→ₗ[A] K⧸range (Algebra.linearMap A K):=degreeCast e (zero_add 1)
 let n:k.X 1→ₗ[A] Localization (sB_c A):=sB_b.symm.toLinearMap∘ₗ
  ⟨⟨fun f=>j∘ₗf 0∘ₗm.symm.toLinearMap,fun u v=>sA_K fun _=>map_add j (u 0 _) (v 0 _)⟩,
   fun a u=>sA_K fun _=>map_smul j a (u 0 _)⟩
 rw[((sA_bZ K 0).injective (((sA_bZ K 0).apply_symm_apply x).trans (m.apply_symm_apply x).symm):
  _=sA_m D 0 (m.symm x) (sA_aH K 0 0 1 _)),sA_I,sA_I]
 let o:DDK.X (0-1):=fun p=>if I:p=1 then
  -(degreeCast e (by subst I;rfl:0=p+(0-1))∘ₗmul A K x∘ₗl∘ₗn∘ₗdegreeCast k I) else 0
 have t:∀{q},q≠1→∀ v,o q v=0:=fun h _=>by dsimp only[o];rw[dif_neg h];rfl
 have s:∀{q} (h:q=1) v,o q v=-degreeCast e (by subst h;rfl:0=q+(0-1)) (x*l (n (degreeCast k h
  v))):=by
  rintro _ rfl _;dsimp only[o];rw[dif_pos rfl];rfl
 refine(sA_al DDK 0 _ _).mpr ⟨o,sA_j fun p f=>(sA_v k e (sA_h 0 1) o p f).trans ?_⟩
 rw[show sA_a (0-1)=-1 from rfl,neg_one_smul,sub_neg_eq_add]
 change _=w p ((g.f p).hom f)-sA_a (0*p)•degreeCast e (add_comm 0 p) (f 0 (m.symm x))
 rw[zero_mul,sA_aT,one_smul];by_cases r:p=1
 · subst r;let z:=n f;refine(sB_v e (add_zero 1)).injective ?_
   change degreeCast e (add_zero 1) _=degreeCast e (add_zero 1) _
   refine((congrArg (degreeCast e (add_zero 1)) ((add_eq_left.mpr (by
    rw[t (by omega)];exact map_zero _)).trans
    ((congrArg _ (s rfl f)).trans (map_neg (e.d _ _).hom _)))).trans
    ((map_neg (degreeCast e _) _).trans (congrArg Neg.neg
     ((sB_r (rfl:(1:ℤ)+(0-1)=0) (add_zero 1) _).trans
      (congrArg sB_d ((sA_k e _ _ _).trans ((sA_u e _ _).trans
       (congrArg (fun v=>x*l (n v)) (sA_u k rfl f))))))))).trans ?_
   rw[map_sub,H,(sA_k e (add_zero 1).symm (add_zero 1) _).trans (sA_u e _ _),
    (E f:sA_Z A _ 1 ((g.f 1).hom f)=c z),sA_k e (add_comm 0 1) (add_zero 1) _,
    show degreeCast e ((add_comm 0 1).trans (add_zero 1)) (f 0 (m.symm x))=sB_b z x from (sA_y
     (sB_b.apply_symm_apply _) x).symm,
    congrArg (fun v=>sB_b v x) (L z),map_add,map_sum,LinearMap.add_apply,LinearMap.sum_apply,
    sB_o,mul_comm (l z)]
   exact eq_sub_iff_add_eq.mpr ((neg_add_cancel_left _ _).trans (sum_congr rfl fun i _=>
    congrArg sB_f (show sB_a (c z i)*b i*sB_a x=sB_a x*b i*sB_a (c z i) by ring)))
 · by_cases F:p=0
   · subst F
     refine((add_eq_right.mpr (by rw[t r];exact map_zero _)).trans
      ((congrArg _ (s (zero_add 1) _)).trans ((map_neg (degreeCast e _) _).trans
       (congrArg Neg.neg (sA_k e _ _ _))))).trans ?_
     rw[G];refine Eq.trans ?_ (zero_sub _).symm
     let B:K→ₗ[A] K:=degreeCast e (zero_add 0)∘ₗf 0∘ₗm.symm.toLinearMap
     change -(x*l (n ((k.d 0 1).hom f)))=-B x
     have M:n ((k.d 0 1).hom f)=sB_a (B 1):=(sB_b (A:=A)).injective (sA_K fun y=>
      (sA_y (sB_b.apply_symm_apply _) y).trans (((congrArg j ((sA_v D e rfl f 0 (m.symm y)).trans
       (sub_eq_self.mpr (by rw[sA_aH,map_zero,map_zero,smul_zero])))).trans
       ((sB_r (zero_add 0) (zero_add 1) _).trans (congrArg sB_d (sB_q B y)))).trans (sB_o _
        y).symm))
     exact congrArg Neg.neg (((congrArg (x*l ·) M).trans ((congrArg (x* ·) (J _)).trans
      (mul_comm x _))).trans (sB_q B x).symm)
   · exact(sB_g (by omega) (by omega) _).trans (sB_g (by omega) (by omega) _).symm
private lemma sB_U (d : ℕ) (hd : 1 ≤ d) (hg : completionDegree A = (d : Cardinal.{u})) :
 let K:=FractionRing A;let a:=dedekindInjRes A;let l:=sA_f A K 0;let r:=sA_b l a;let DDK:=sA_b r a
 (∀ n,n≠1→IsZero (r.homology n))∧(∀ n,n≠0→IsZero (DDK.homology n))∧
 Nonempty (r.homology 1≃ₗ[A] (Fin (d-1)→K))∧
 Nonempty (DDK.homology 0≃ₗ[A] (Fin ((d-1)^2)→K))∧
 (2≤ d→Injective (homologyMap (sA_F a l) 0).hom∧
  Nonempty ((DDK.homology 0⧸range (homologyMap (sA_F a l) 0).hom)≃ₗ[A] (Fin (d*(d-2))→K)))∧
 (sA_i (sA_F a l)↔d=2):=by
 let K:=FractionRing A;let a:=dedekindInjRes A;let l:=sA_f A K 0;let r:=sA_b l a
 let DDK:=sA_b r a;let V:=Fin (d-1)→K;let U:=sA_Z A V 1
 obtain⟨c0,c,b,h0,W,I,J⟩:=sB_R hg;obtain⟨H,g,P,s,N⟩:=sB_ab W I J
 obtain⟨R,B,E⟩:=sB_X (d-1) 1 (.refl A V) W I J
 let k:=(sA_N _ (s 0)).symm.trans ((sA_ad _ (sub_self 1).symm).trans B)
 have o:∀ n,n≠0→ sA_g DDK n:=fun n h=>(sA_af (s n)).mp (R n (by omega))
 have m:∀ x:K,k (sA_c (sA_F a l) 0 ((sA_bZ K 0).symm x))=fun i=>Pi.single i x:=fun x=>by
  let u:V→ₗ[A] K⧸range (Algebra.linearMap A K):=∑ i,sB_b (sB_a x*b i)∘ₗproj i
  let w:(sA_b (sA_f A V 1) a).X (1-1):=fun p=>if F:p=1 then
   degreeCast a (by subst F;rfl:1=p+(1-1))∘ₗu∘ₗU.toLinearMap∘ₗdegreeCast _ F else 0
  have Z:((sA_b (sA_f A V 1) a).d (1-1) (1-1+1)).hom w=0:=sA_j fun p z=>
   if F:p=1 then F▸sB_g (by omega) (by omega) _
   else by rw[sA_v _ a rfl,sA_aH,sA_z (sA_8 V F) z];simp
  rw[←sB_ac h0 J N x Z (fun v=>by
    dsimp only[w];rw[dif_pos rfl];refine congrArg (degreeCast a (add_zero 1).symm) ?_
    change u (U v)=_;simp only[u,LinearMap.sum_apply];rfl)
   fun _=>by dsimp only[w];rw[dif_neg zero_ne_one];rfl]
  refine(congrArg ((sA_ad _ (sub_self 1).symm).trans B) ((sA_N _ (s 0)).symm_apply_apply _)).trans
   (funext fun i=>(E w Z i).trans ((congrArg c ((congrArg _ (sA_K fun y=>?_)).trans
    (sB_b.symm_apply_apply _))).trans (I i x)))
  change u (Pi.single i y)=_;rw[LinearMap.sum_apply]
  exact(sum_eq_single i (fun _ _ h=>(congrArg (sB_b _) (Pi.single_eq_of_ne (M:=fun _=>K) h y)).trans
   (map_zero _))
   fun h=>absurd (mem_univ i) h).trans (congrArg (sB_b _) (Pi.single_eq_same (M:=fun _:Fin (d-1)=>K)
    i y))
 exact⟨fun n h=>(sA_aa r n).mpr (P n h),fun n h=>(sA_aa DDK n).mpr (o n h),
  ⟨(sA_5 r 1).trans H⟩,⟨(sA_5 DDK 0).trans (k.trans ((LinearEquiv.curry A K _ _).symm.trans
   (.funCongrLeft A K (finProdFinEquiv.trans (finCongr (sq (d-1)).symm)).symm)))⟩,
  fun L=>sB_2 L (homologyMap (sA_F a l) 0).hom ((sA_5 l 0).trans (sA_bZ K 0))
   ((sA_5 DDK 0).trans k) fun z=>(congrArg k ((sA_y (congrArg Hom.hom (sA_ce (sA_F a l) 0)) z).trans
    (congrArg (sA_c _ 0) ((sA_bZ K 0).symm_apply_apply _).symm))).trans (m _),
  by
   let G:K→Fin (d-1)→Fin (d-1)→K:=fun x i=>Pi.single i x;have D:sA_B (sA_F a l) 0↔Bijective G:=
    ⟨fun h=>sB_s (fun x=>(m x).symm) (k.bijective.comp (h.comp (sA_bZ K 0).symm.bijective)),
     fun h=>sA_bb (sA_bZ K 0).symm.bijective (sA_bE k.bijective (sB_s m h))⟩
   refine⟨fun h=>by_contra fun _=>?_,fun h n=>if O:n=0 then by
    subst h;subst O;let z:Fin (2-1):=⟨0,by omega⟩
    exact D.mpr ⟨fun _ _ e=>by
     simpa[G] using congrFun (congrFun e z) z,fun q=>⟨q z z,funext fun i=>
     funext fun j=>by
      rw[show i=z from Fin.ext (by omega),show j=z from Fin.ext (by omega)];exact(Pi.single_eq_same
      (M:=fun _=>K) z _)⟩⟩
    else sA_aE _ (sA_aU K O) (o n O)⟩
   have Y:=D.mp (h 0)
   by_cases d1:d=1;· subst d1;exact one_ne_zero (α:=K) (Y.1 (funext fun i=>Fin.elim0 i))
   let S:Fin (d-1):=⟨0,by omega⟩;let T:Fin (d-1):=⟨1,by omega⟩
   obtain⟨x,hx⟩:=Y.2 (Pi.single (M:=fun _=>Fin (d-1)→K) S (Pi.single T 1))
   have t:=congrFun (congrFun hx S) T;dsimp only[G] at t
   rw[Pi.single_eq_same,Pi.single_eq_same,Pi.single_eq_of_ne (M:=fun _=>K) (by
    simp[S,T,Fin.ext_iff])] at t
   exact one_ne_zero t.symm⟩
private lemma sB_Y {R : Type u} [CommRing R] [IsDomain R] :∃ f:sA_f R R 0⟶dedekindInjRes R,sA_i
 f:=by
 let b:=sA_Z R R 0
 let f:sA_f R R 0⟶dedekindInjRes R:=sA_T (fun n=>if h:n=0 then
  degreeCast _ h.symm∘ₗAlgebra.linearMap R (FractionRing R)∘ₗb.toLinearMap∘ₗdegreeCast _ h else 0)
  fun n x=>by
   by_cases h:n=0;· subst h;exact((sA_W (range (Algebra.linearMap R (FractionRing R)))).mpr ⟨b
    x,rfl⟩).symm
   rw[dif_neg h,LinearMap.zero_apply,map_zero,sA_aH,map_zero]
 refine⟨f,fun n=>?_⟩;by_cases e:n=0
 · subst e;refine⟨(sA_ab _).mpr fun q j=>?_,fun q=>?_⟩
   · obtain⟨z,c,rfl⟩:=sA_o _ 0 q;obtain⟨y,i⟩:=(sA_r (dedekindInjRes R) 0 _).mp ((sA_I f 0 z
     c).symm.trans j)
     rw[sB_g (by omega) (by omega) y,map_zero] at i
     exact(sA_r _ 0 c).mpr ⟨0,(map_zero _).trans (b.injective
      (b.map_zero.trans (IsFractionRing.injective R (FractionRing R) (i.symm.trans (map_zero
       _).symm)).symm))⟩
   · obtain⟨z,c,rfl⟩:=sA_o (dedekindInjRes R) 0 q;obtain⟨a,k⟩:=(sA_W _).mp c
     exact⟨sA_m _ 0 (b.symm a) (sA_aH R 0 0 1 _),(sA_I f 0 _ _).trans (congrArg sA_s (sA_A
      (by change algebraMap R (FractionRing R) (b (b.symm a))=z;rwa[b.apply_symm_apply])))⟩
 · refine sA_aE f (sA_aU R e) fun z _=>?_
   by_cases g:n=1;· subst g;exact sA_M _ z
   exact⟨0,(map_zero _).trans (sB_g e g z).symm⟩
private lemma sB_7 :sA_i (homothetyMap (dedekindInjRes A)):=fun n=>by
 let K:=FractionRing A;let c:=dedekindInjRes A;let E:=sA_b c c;let e:=sA_Z A A 0
 have H:sB_d (R:=A) 1=0:=(sA_W _).mpr ⟨1,map_one (algebraMap A K)⟩;by_cases D:n=0
 · subst D;refine⟨(sA_ab _).mpr fun q M=>?_,fun q=>?_⟩
   · obtain⟨z,G,rfl⟩:=sA_o _ 0 q
     obtain⟨u,N⟩:=(sA_r E 0 ((sA_p (homothetyMap c) 0 1 z).trans ((congrArg _ G).trans (map_zero
      _)))).mp M
     have t:=(congrArg (fun f:E.X 0=>(f 0 (1:K):K)) N.symm).trans (sA_v c c (sA_h 0 1) u 0 (1:K))
     rw[sB_g (by omega) (by omega) (u 0 (1:K)),show (c.d 0 (0+1)).hom (1:K)=0 from H,
      map_zero,map_zero,map_zero,smul_zero,sub_zero] at t
     change e z•(1:K)=0 at t;rw[sB_e,mul_one] at t
     exact(sA_r _ 0 G).mpr ⟨0,(map_zero _).trans (e.injective
      (e.map_zero.trans (IsFractionRing.injective A K (t.trans (map_zero _).symm)).symm))⟩
   · obtain⟨f,J,rfl⟩:=sA_o E 0 q;let w:K→ₗ[A] K:=f 0
     have i:∀ x,sB_d (w x)=f 1 (sB_d x):=fun x=>sub_eq_zero.mp (by
      have t:=(sA_v c c rfl f 0 x).symm.trans (show ((E.d 0 (0+1)).hom f) 0 x=0 by rw[J];rfl)
      rwa[sA_aT,one_smul] at t)
     let z:=sB_b.symm (f 1∘ₗsB_d)
     obtain⟨y,O⟩:=sB_B.mp (show sB_f z=0 by
      have:sB_b z 1=0:=(sA_y (sB_b.apply_symm_apply _) 1).trans (by
       change f 1 (sB_d (1:K))=0;rw[H];exact(f 1).map_zero)
      change sB_f (z*sB_a 1)=0 at this;rwa[map_one,mul_one] at this)
     obtain⟨a,F,_⟩:=sB_S (((sB_b (A:=A)).injective (sA_K fun x=>by
      rw[sB_o,sB_b.apply_symm_apply,←sB_q w];exact i x)).trans O)
     refine⟨sA_m _ 0 (e.symm a) (sA_aH A 0 0 1 _),(sA_I _ 0 _ _).trans ((sA_al E 0 _ _).mpr
      ⟨0,(map_zero _).trans (eq_comm.mp (sub_eq_zero.mpr (sA_j fun p v=>?_)))⟩)⟩
     by_cases k:p=0
     · subst k;let B:K:=v;change e (e.symm a)•B=w B;rw[e.apply_symm_apply,sB_e,←F,sB_q w B]
     · by_cases l:p=1
       · subst l;obtain⟨x,rfl⟩:=sA_M _ v;change e (e.symm a)•sB_d x=f 1 (sB_d x)
         rw[e.apply_symm_apply,←map_smul,←i,sB_e,←F,sB_q w x]
       · exact(sB_g (by omega) (by omega) _).trans (sB_g (by omega) (by omega) _).symm
 · refine sA_aE _ (sA_aU A D) fun f _=>?_
   by_cases I:n=1
   · subst I;obtain⟨x,y,o⟩:=sB_l (sB_b.symm (f 0))
     let P:=liftQ (range (Algebra.linearMap A K)) (sB_b (algebraMap _ _ (-y))) (by
      rintro _ ⟨r,rfl⟩;change sB_f (_*sB_a (algebraMap A K r))=0
      rw[sB_h,←map_mul];exact sB_B.mpr ⟨_,rfl⟩)
     refine⟨fun p=>if g:p=0 then degreeCast c (by omega:0=p+(1-1))∘ₗmul A K x∘ₗdegreeCast c g
      else if h:p=1 then degreeCast c (by omega:1=p+(1-1))∘ₗP∘ₗdegreeCast c h else 0,
      sA_j fun p z=>(sA_v c c (sA_h 1 1) _ p z).trans ?_⟩
     rw[show sA_a (1-1)=1 from rfl,one_smul];by_cases g:p=0
     · subst g;rw[dif_pos rfl,dif_neg (by omega),dif_pos (zero_add 1)]
       let j:K:=z;change sB_d (x*j)-sB_b (algebraMap _ _ (-y)) j=f 0 j
       rw[map_neg,map_neg,LinearMap.neg_apply,sub_neg_eq_add,←sB_o,←LinearMap.add_apply,←map_add,←o]
       exact sA_y (sB_b.apply_symm_apply _) j
     · by_cases h:p=1;· subst h;exact(sB_g (by omega) (by omega) _).trans (sB_g (by omega) (by
       omega) _).symm
       rw[sB_g g h z,dif_neg g,dif_neg h];simp
   · refine⟨0,(map_zero _).trans (sA_j fun p z=>Eq.symm ?_)⟩
     by_cases g:p=0;· subst g;exact sB_g (by omega) (by omega) _
     by_cases h:p=1
     · subst h;by_cases L:n=-1
       · subst L;obtain⟨x,rfl⟩:=sA_M _ z;obtain⟨⟨a,s⟩,hs⟩:=surj (nonZeroDivisors A) x
         let v:K:=degreeCast c (add_neg_cancel 1) (f 1 (sB_d x))
         refine(sB_v c (add_neg_cancel 1)).injective (((mul_eq_zero (a:=algebraMap A K s.1)
          (b:=v)).mp ?_).resolve_left (sB_m s.2))
         have m:s.1•sB_d x=0:=by
          rw[←map_smul,sB_e,mul_comm];exact(sA_W (range (Algebra.linearMap A K))).mpr ⟨a,hs.symm⟩
         exact(sB_e s.1 v).symm.trans (((degreeCast c _).map_smul s.1 _).symm.trans
          ((congrArg (degreeCast c _) (((f 1).map_smul s.1 _).symm.trans ((congrArg (f 1) m).trans
           (f 1).map_zero))).trans (map_zero _)))
       · exact sB_g (by omega) (by omega) _
     · rw[sB_g g h z];exact(f p).map_zero

private lemma sB_K :¬Module.Finite A (FractionRing A):=fun _=>by
 obtain⟨w,b⟩:=exists_irreducible A;obtain⟨s,k⟩:=Module.Finite.fg_top (R:=A) (M:=FractionRing A)
 choose n a j using fun x:s=>sB_z b x.1;let N:=sup univ n
 obtain⟨m,c,g,h⟩:=mem_span_set'.mp (by
  rw[k];trivial:(algebraMap A _ (w^(N+1)))⁻¹∈Submodule.span A _)
 refine sB_M b ((sA_W _).mpr ⟨∑ i:Fin m,c i*a (g i)*w^(N-n (g i)),?_⟩)
 have e:algebraMap A (FractionRing A) w≠0:=by simpa using sB_j b 1
 refine mul_right_cancel₀ e (Eq.trans ?_ (inv_mul_cancel₀ e).symm)
 have t:=congrArg (· *algebraMap A _ (w^N)) h
 rw[sum_mul] at t;rw[map_sum];refine(congrArg (· *_) ((sum_congr rfl fun i _=>?_).trans t)).trans
  (by rw[mul_assoc,←map_mul,←pow_succ,inv_mul_cancel₀ (sB_j b (N+1))])
 change algebraMap A _ _=_;rw[map_mul,j (g i),←mul_smul,sB_e,mul_assoc]
 exact congrArg (_* ·) ((eq_inv_mul_iff_mul_eq₀ (sB_j b _)).mpr
  (by rw[←map_mul,←pow_add,Nat.add_sub_of_le (le_sup (mem_univ _))]))
end
section
open CategoryTheory Limits HomologicalComplex LinearMap Submodule Function ModuleCat
open DerivedCategory HomotopyCategory Localization Pretriangulated
private lemma sB_6.{w} (B : Type) [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] :
 Nonempty (HasDerivedCategory.{w} (ModuleCat.{0} B)):=by
 let _:=HasDerivedCategory.standard (ModuleCat.{0} B)
 have a5:∀(N:Type) [AddCommGroup N][Module B N],∃(E:Type) (_:AddCommGroup E) (_:Module B E)
  (f:N→ₗ[B] E),Module.Injective B E∧Injective f:=fun N _ _=>by
  let p:(N→₀B)→ₗ[B] N:=Finsupp.linearCombination B id
  have H:Surjective p:=fun y=>⟨.single y 1,by simp[p]⟩
  let j:(N→₀B)→ₗ[B] (N→₀FractionRing B):=Finsupp.mapRange.linearMap (Algebra.linearMap B _);let
   S:=map j (ker p)
  have hF:Module.Injective B (N→₀FractionRing B):=sB_x fun a ha f=>
   ⟨f.mapRange ((algebraMap B _ a)⁻¹* ·) (mul_zero _),Finsupp.ext fun i=>
    (sB_e a _).trans (mul_inv_cancel_left₀ (sB_m (mem_nonZeroDivisors_of_ne_zero ha)) (f i))⟩
  let O:=p.quotKerEquivOfSurjective H;have a0:ker p≤ ker (S.mkQ∘ₗj):=fun x h=>(sA_W S).mpr ⟨x,h,rfl⟩
  let f:=liftQ (ker p) (S.mkQ∘ₗj) a0∘ₗO.symm.toLinearMap
  exact⟨_,_,_,f,sB_D hF S,(sA_ab f).mpr fun y I=>by
   obtain⟨x,rfl⟩:=H y
   obtain⟨z,hz,e⟩:=(sA_W S).mp (show S.mkQ (j x)=0 from
    (congrArg (liftQ _ _ a0) (O.symm_apply_apply ((ker p).mkQ x)).symm).trans I)
   rwa[←Finsupp.mapRange_injective _ (map_zero _) (IsFractionRing.injective B _) e]⟩
 have o:∀{X Y E:Type} [AddCommGroup X][AddCommGroup Y][AddCommGroup E]
  [Module B X][Module B Y][Module B E],Module.Injective B E→∀(d:X→ₗ[B] Y) (u:X→ₗ[B] E),
  ker d≤ ker u→∃ s:Y→ₗ[B] E,∀ x,s (d x)=u x:=fun M d u hk=>
  let e:=d.quotKerEquivRange
  let ⟨s,hs⟩:=M.out (range d).subtype Subtype.val_injective (liftQ _ u hk∘ₗe.symm.toLinearMap)
  ⟨s,fun x=>(hs ⟨d x,x,rfl⟩).trans (congrArg (liftQ _ u hk) (e.symm_apply_apply ((ker d).mkQ x)))⟩
 have _:LocallySmall.{w} (DerivedCategory (ModuleCat.{0} B)):=⟨fun U V=>by
  let Qq:=quotient (ModuleCat.{0} B) (.up ℤ);let P:=subcategoryAcyclic (ModuleCat.{0} B)
  let X:=Q.objPreimage U;let Y:=Q.objPreimage V
  choose E iG iM f0 M a7 using fun n=>a5 (sA_d Y n⧸sA_e Y n)
  let Q1:=fun n=>E n⧸range (f0 n);let q:=fun n=>(range (f0 n)).mkQ
  choose fn A using fun n=>(M n).out (sA_d Y n).subtype Subtype.val_injective (f0 n∘ₗ(sA_e Y n).mkQ)
  choose J T using fun n=>o (sB_D (M n) _) (Y.d n (n+1)).hom (q n∘ₗfn n)
   fun x hx=>(congrArg (q n) (A n ⟨x,hx⟩)).trans ((sA_W _).mpr ⟨_,rfl⟩)
  let sh:∀{a b},a=b→Q1 a≃ₗ[B] Q1 b:=fun h=>h▸.refl B _;let l:=sA_aA (fun m=>of B (E m×Q1 (m-1)))
   (fun m=>prod 0 ((sh (sA_D m 1).symm).toLinearMap∘ₗq m∘ₗfst B _ _)) fun _ _=>Prod.ext rfl (by
    simp)
  have G:∀{i j} (h:i+1=j) x,(l.d i j).hom x=(0,sh (eq_sub_of_add_eq h) (q i x.1)):=by
   rintro i _ rfl x;exact sA_aB (fun k=>of B (E k×Q1 (k-1))) _ _ rfl x
  obtain⟨F,a6⟩:∃ F:Y⟶l,IsIso (Q.map F):=by
   let F:Y⟶l:=sA_T (fun m=>prod (fn m) (J (m-1)∘ₗdegreeCast Y (sA_h m 1).symm)) fun m x=>
    Prod.ext (((A (m+1) ⟨_,sA_V Y m (m+1) _ x⟩).trans
     ((congrArg (f0 _) ((sA_r Y (m+1) _).mpr ⟨degreeCast Y (sA_D m 1).symm x,sA_q Y _ rfl x⟩)).trans
      (map_zero _))).trans
     (congrArg Prod.fst (G rfl _)).symm)
     (((fun k (e1:m+1=k+1) (e2:k=m)=>by
      subst e2;exact T k x:
      ∀ k (e1:m+1=k+1) (e2:k=m),J k (degreeCast Y e1 _)=sh e2.symm _)
      _ (sA_h _ 1).symm (sA_D m 1)).trans (congrArg Prod.snd (G rfl (fn m x,_))).symm)
   exact⟨F,(sA_ay F).mpr fun m=>⟨(sA_ab _).mpr fun w hw=>by
    obtain⟨y,I,rfl⟩:=sA_o Y m w;obtain⟨p,H⟩:=(sA_r l m _).mp ((sA_I F m y I).symm.trans hw)
    rw[G (sA_h m 1)] at H;exact a7 m ((A m ⟨y,I⟩).symm.trans ((congrArg Prod.fst H).symm.trans
     (map_zero _).symm)),
    fun w=>by
     obtain⟨p,H,rfl⟩:=sA_o l m w;rw[G rfl] at H
     obtain⟨c,hc⟩:=(sA_W _).mp ((sh _).injective ((congrArg Prod.snd H).trans (map_zero
      _).symm));obtain⟨y,I,rfl⟩:=sA_o Y m c
     obtain⟨b,hb⟩:=sA_M _ (J (m-1) (degreeCast Y (sA_h m 1).symm y)-p.2)
     exact⟨sA_m Y m y I,(sA_I F m y I).trans ((sA_al l m _ _).mpr ⟨(b,0),(G (sA_h m 1) _).trans
      (Prod.ext (sub_eq_zero.mpr ((A m ⟨y,I⟩).trans hc)).symm hb)⟩)⟩⟩⟩
  have h0:∀(Zh:HomotopyCategory _ (.up ℤ)) (g:Zh⟶Qq.obj l),P Zh→ g=0:=fun Zh g R=>by
   obtain⟨Z,rfl⟩:=quotient_obj_surjective Zh;rw[show P=subcategoryAcyclic _ from
    rfl,mem_subcategoryAcyclic_iff] at R
   have hZ:∀ k,sA_g Z k:=fun k=>(sA_aa Z k).mp (.of_iso (R k) ((homologyFunctorFactors _ _ k).app
    Z).symm)
   rw[←quotient_map_out g];let K:Z⟶l:=g.out
   choose s1 a4 using fun m=>o (M m) (Z.d m (m+1)).hom (fst B _ _∘ₗ(K.f m).hom) fun z hz=>by
    obtain⟨x,rfl⟩:=hZ m z hz;exact congrArg Prod.fst ((sA_p K (m-1) m x).symm.trans (G (sA_h m 1)
     _))
   choose s2 a8 using fun m=>o (sB_D (M (m-1)) _) (Z.d m (m+1)).hom
    (snd B _ _∘ₗ(K.f m).hom-q (m-1)∘ₗs1 (m-1)∘ₗdegreeCast Z (sA_h m 1).symm) fun z hz=>by
     obtain⟨x,rfl⟩:=hZ m z hz;refine sub_eq_zero.mpr ((congrArg Prod.snd
      ((sA_p K (m-1) m x).symm.trans (G (sA_h m 1) _))).trans (congrArg (q _) (Eq.symm ?_)))
     exact(congrArg (s1 _) (sA_q Z rfl (sA_h m 1).symm x)).symm.trans (a4 (m-1) x)
   let v:∀ i j,Z.X i⟶l.X j:=fun i j=>
    if h:j+1=i then ofHom (prod (s1 j) (s2 j)∘ₗdegreeCast Z h.symm) else 0
   have a3:∀ i j (e:j+1=i) w,(v i j).hom w=(s1 j (degreeCast Z e.symm w),s2 j (degreeCast Z e.symm
    w)):=
    fun i j e w=>congrArg (fun u:Z.X i⟶l.X j=>u.hom w) (dif_pos e)
   exact(eq_of_homotopy K 0 ⟨v,fun _ _ h=>dif_neg h,fun m=>by
    rw[dNext_eq v (rfl:(ComplexShape.up ℤ).Rel m (m+1)),
     prevD_eq v (sA_h m 1:(ComplexShape.up ℤ).Rel (m-1) m)]
    refine hom_ext (sA_K fun z=>?_)
    have a1:(v (m+1) m).hom ((Z.d m (m+1)).hom z)=(_,_):=
     (a3 (m+1) m rfl _).trans (Prod.ext (a4 m z) (a8 m z))
    have a2:(l.d (m-1) m).hom ((v m (m-1)).hom z)=
     ((0:E m),q (m-1) (s1 (m-1) (degreeCast Z (sA_h m 1).symm z))):=
     (G (sA_h m 1) _).trans (by rw[a3 m (m-1) (sA_h m 1) z];rfl)
    change (K.f m).hom z=(v (m+1) m).hom ((Z.d m (m+1)).hom z)+(l.d (m-1) m).hom ((v m (m-1)).hom
     z)+0
    rw[add_zero,a1,a2];exact Prod.ext (add_zero _).symm (_root_.sub_add_cancel _ _).symm⟩).trans
     (Functor.map_zero _ _ _)
  have hs:Surjective (fun f:Qq.obj X⟶Qq.obj l=>Qh.map f):=fun g=>by
   obtain⟨t,rfl⟩:=exists_leftFraction Qh P.trW g;rcases t.hs with⟨W,_,_,hT,hW⟩
   obtain⟨r,hr⟩:∃ r,𝟙 _=t.s≫r:=Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (𝟙 _)
    (h0 _ _ (P.le_shift (-1:ℤ) W hW))
   refine⟨t.f≫r,Eq.symm ?_⟩
   have v:=congrArg (· ≫Qh.map r) (t.map_comp_map_s Qh (inverts Qh P.trW))
   rwa[Category.assoc,←Functor.map_comp,←hr,CategoryTheory.Functor.map_id,Category.comp_id,
    ←Functor.map_comp] at v
  let eQ:=quotientCompQhIso (ModuleCat.{0} B)
  obtain⟨S,⟨e0⟩⟩:=@small_map _ _ (small_of_surjective hs:Small.{0} _) (Iso.homCongr (eQ.app
   X≪≫Q.objObjPreimageIso U)
   (eQ.app l≪≫(@asIso _ _ _ _ _ a6).symm≪≫Q.objObjPreimageIso V)).symm
  exact⟨ULift.{w} S,⟨e0.trans Equiv.ulift.symm⟩⟩⟩
 let e:=ShrinkHoms.equivalence.{w} (DerivedCategory (ModuleCat.{0} B))
 have _:=Functor.IsLocalization.of_equivalence_target Q (HomologicalComplex.quasiIso _ _) (Q ⋙
  e.functor) e (.refl _)
 exact⟨{D:=ShrinkHoms _,L:=Q ⋙ e.functor}⟩
end

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_165582.main) := by
  intro H
  obtain ⟨A, a, b, c, d, _, g⟩ := sB_V 2 1 Nat.prime_two
  simp only [Nat.cast_ofNat, pow_one] at g
  let _ := a; let _ := b; let _ := c; let _ := d
  obtain ⟨D⟩ := sB_6 A
  let _ := D
  obtain ⟨f, bf⟩ := sB_Y (R := A)
  let R : OMA.S_mo_165582.DualizingComplex A :=
    ⟨sA_f A A 0,
      fun n => (sA_ao (sA_f A A 0) n).mpr (if h : n = 0 then by
        subst h; exact .equiv (sA_bZ A 0).symm
        else sA_bg (sA_aU A h)),
      ⟨0, 0, fun n _ => (sA_aa _ n).mpr (sA_aU A (by omega))⟩,
      dedekindInjRes A, sB_J, f, (sA_ay f).mpr bf, (sA_ay _).mpr sB_7⟩
  have hM : OMA.S_mo_165582.IsBoundedComplex (sA_f A (FractionRing A) 0) :=
    ⟨0, 0, fun _ _ => sA_8 _ (by omega)⟩
  have hq : CategoryTheory.IsIso
      (DerivedCategory.Q.map (OMA.S_mo_165582.bidualityMap R.injRes
        (sA_f A (FractionRing A) 0))) :=
    (sA_ay _).mpr ((sB_U 2 (by omega) g).2.2.2.2.2.mpr rfl)
  have hf := @H A a inferInstance D R (sA_f A (FractionRing A) 0) hM hq
  have _ : Module.Finite A (sA_d (sA_f A (FractionRing A) 0) 0 ⧸ sA_e _ 0) :=
    (sA_ao _ 0).mp (hf 0)
  exact sB_K (A := A) (.equiv (sA_bZ (FractionRing A) 0))
