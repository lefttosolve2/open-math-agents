import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Mathlib.RingTheory.Smooth.Basic

/-!
# Rationally Contractible Injective Resolutions of Presheaves on `Sm/k` (MO 401099)

For a field `k`, let `Sm/k` be the category of smooth schemes of finite type over `Spec k`, and
for a presheaf `F : (Sm/k)^op -> Ab` define the presheaf
`C(F)(X) = colim_{X x {0, 1} <= U <= X x_k A^1_k} F(U)` over Zariski open neighborhoods `U` of
the union of the zero and unit sections in `X x_k A^1_k`, equipped with the section pullback
morphisms `i_0^*, i_1^* : C(F) -> F`. A presheaf `F` is rationally contractible if there exists
`h : F -> C(F)` with `i_1^* o h = id_F` and `i_0^* o h = 0`. MathOverflow 401099 asks whether
every rationally contractible presheaf embeds into a rationally contractible injective presheaf,
and if so whether it admits a rationally contractible injective resolution.
-/

open CategoryTheory AlgebraicGeometry Limits Opposite

namespace OMA.S_mo_401099

universe u

noncomputable section

/-- The base scheme `Spec k` of a field `k`. -/
abbrev baseSpec (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of k)

/-- Smooth schemes of finite type over `k` (objects of `Sm/k`). -/
def IsSmoothOfFiniteType (k : Type u) [Field k] (X : Over (baseSpec k)) : Prop :=
  Smooth X.hom ∧ LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom

/-- The category `Sm/k` of smooth schemes of finite type over `k`. -/
abbrev Sm (k : Type u) [Field k] : Type (u + 1) :=
  ObjectProperty.FullSubcategory (IsSmoothOfFiniteType k)

/-- Presheaves of abelian groups `F : (Sm/k)^op -> Ab`. -/
abbrev AbPresheaf (k : Type u) [Field k] : Type (u + 1) :=
  (Sm k)ᵒᵖ ⥤ AddCommGrpCat.{u}

/-- The affine line `A^1_k = Spec k[T]` over `k`. -/
abbrev affineLine (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of (Polynomial k))

/-- Structure morphism `A^1_k -> Spec k`. -/
def affineLineHom (k : Type u) [Field k] : affineLine k ⟶ baseSpec k :=
  Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))

/-- The `k`-rational point `c : Spec k -> A^1_k` corresponding to evaluation at `c : k`. -/
def affineLinePoint (k : Type u) [Field k] (c : k) : baseSpec k ⟶ affineLine k :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom c))

/-- Underlying scheme `X x_k A^1_k` for `X` in `Sm/k`. -/
abbrev cylScheme {k : Type u} [Field k] (X : Sm k) : Scheme.{u} :=
  pullback X.obj.hom (affineLineHom k)

/-- Structure morphism `X x_k A^1_k -> Spec k`. -/
def cylHom {k : Type u} [Field k] (X : Sm k) : cylScheme X ⟶ baseSpec k :=
  pullback.fst X.obj.hom (affineLineHom k) ≫ X.obj.hom

/-- Functorial action `(f x id) : Y x_k A^1_k -> X x_k A^1_k` for `f : Y -> X` in `Sm/k`. -/
def cylSchemeMap {k : Type u} [Field k] {Y X : Sm k} (f : Y ⟶ X) :
    cylScheme Y ⟶ cylScheme X :=
  pullback.lift (pullback.fst Y.obj.hom (affineLineHom k) ≫ f.hom.left)
    (pullback.snd Y.obj.hom (affineLineHom k))
    ((Category.assoc _ _ _).trans
      ((congrArg _ (Over.w f.hom)).trans pullback.condition))

/-- Section `i_c : X -> X x_k A^1_k` identifying `X` with `X x {c}`. -/
def cylSection {k : Type u} [Field k] (X : Sm k) (c : k) : X.obj.left ⟶ cylScheme X :=
  pullback.lift (𝟙 X.obj.left) (X.obj.hom ≫ affineLinePoint k c)
    ((Category.id_comp _).trans
      ((Category.comp_id X.obj.hom).symm.trans
        ((congrArg (X.obj.hom ≫ ·)
          (((Spec.map_id (CommRingCat.of k)).symm.trans
            (congrArg Spec.map (CommRingCat.hom_ext
              (RingHom.ext fun _ => Polynomial.eval_C.symm)))).trans
            (Spec.map_comp _ _))).trans
          (Category.assoc _ _ _).symm)))

/-- Poset of Zariski open subsets `U` of `X x_k A^1_k` containing `X x {0, 1}`. -/
def CylNbhd {k : Type u} [Field k] (X : Sm k) : Type u :=
  {U : (cylScheme X).Opens //
    Set.range (cylSection X 0).base ⊆ U ∧ Set.range (cylSection X 1).base ⊆ U}

instance instPartialOrderCylNbhd {k : Type u} [Field k] (X : Sm k) :
    PartialOrder (CylNbhd X) :=
  PartialOrder.lift Subtype.val Subtype.val_injective

/-- Each open neighborhood `X x {0, 1} <= U <= X x_k A^1_k` viewed as an object of `Sm/k`. -/
def nbhdObj {k : Type u} [Field k] (X : Sm k) (U : CylNbhd X) : Sm k :=
  ⟨Over.mk (U.1.ι ≫ cylHom X),
    let _ : Smooth X.obj.hom := X.property.1
    let _ : LocallyOfFiniteType X.obj.hom := X.property.2.1
    let _ : QuasiCompact X.obj.hom := X.property.2.2
    let _ : Algebra.Smooth k (Polynomial k) :=
      { formallySmooth := inferInstance, finitePresentation := inferInstance }
    let _ : Smooth (affineLineHom k) :=
      (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
        ((@RingHom.smooth_algebraMap k (Polynomial k) _ _ _).mpr inferInstance)
    let _ : LocallyOfFiniteType (affineLineHom k) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
        ((@RingHom.finiteType_algebraMap k (Polynomial k) _ _ _).mpr inferInstance)
    let _ : QuasiCompact (affineLineHom k) :=
      (inferInstance :
        QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))))
    let _ : Smooth (cylHom X) :=
      MorphismProperty.comp_mem _ _ _
        (inferInstance : Smooth (pullback.fst X.obj.hom (affineLineHom k))) inferInstance
    let hft : LocallyOfFiniteType (cylHom X) :=
      MorphismProperty.comp_mem _ _ _
        (inferInstance : LocallyOfFiniteType (pullback.fst X.obj.hom (affineLineHom k)))
        inferInstance
    let _ : LocallyOfFiniteType (cylHom X) := hft
    let _ : QuasiCompact (cylHom X) :=
      MorphismProperty.comp_mem _ _ _
        (inferInstance : QuasiCompact (pullback.fst X.obj.hom (affineLineHom k)))
        inferInstance
    let _ : CompactSpace (cylScheme X) :=
      isCompact_univ_iff.mp
        (Set.preimage_univ (f := (cylHom X).base) ▸
          QuasiCompact.isCompact_preimage (f := cylHom X) Set.univ isOpen_univ isCompact_univ)
    let _ : IsLocallyNoetherian (cylScheme X) :=
      ⟨fun V =>
        let topAff : (baseSpec k).affineOpens := ⟨⊤, isAffineOpen_top (baseSpec k)⟩
        let hfg : ((cylHom X).appLE topAff.1 V.1 (Set.mapsTo_univ _ _)).hom.FiniteType :=
          HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (cylHom X) hft
            topAff V (Set.mapsTo_univ _ _)
        let _ : Algebra Γ(baseSpec k, ⊤) Γ(cylScheme X, V.1) :=
          ((cylHom X).appLE topAff.1 V.1 (Set.mapsTo_univ _ _)).hom.toAlgebra
        let _ : Algebra.FiniteType Γ(baseSpec k, ⊤) Γ(cylScheme X, V.1) := hfg
        let _ : IsNoetherianRing Γ(baseSpec k, ⊤) :=
          isNoetherianRing_of_ringEquiv k
            (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
        Algebra.FiniteType.isNoetherianRing Γ(baseSpec k, ⊤) Γ(cylScheme X, V.1)⟩
    let _ : IsNoetherian (cylScheme X) := {}
    ⟨MorphismProperty.comp_mem _ _ _ inferInstance inferInstance,
      MorphismProperty.comp_mem _ _ _ inferInstance inferInstance,
      ⟨fun _ _ _ =>
        U.1.ι.isOpenEmbedding.isInducing.isCompact_iff.mpr
          (TopologicalSpace.NoetherianSpace.isCompact _)⟩⟩⟩

/-- Lift of a scheme morphism into a Zariski open subscheme containing its image. -/
def openLift {S T : Scheme.{u}} (U : S.Opens) (g : T ⟶ S)
    (hg : Set.range g.base ⊆ U) : T ⟶ U :=
  @IsOpenImmersion.lift _ _ _ U.ι g (Scheme.Opens.instIsOpenImmersionι U)
    (U.range_ι.symm ▸ hg)

/-- Open inclusion morphism `U -> V` in `Sm/k` for `U <= V` in `CylNbhd X`. -/
def nbhdIncl {k : Type u} [Field k] {X : Sm k} {U V : CylNbhd X} (h : U ≤ V) :
    nbhdObj X U ⟶ nbhdObj X V :=
  ObjectProperty.homMk
    (Over.homMk ((cylScheme X).homOfLE h)
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ cylHom X) ((cylScheme X).homOfLE_ι h))))

/-- Factored section `i_c : X -> U` in `Sm/k` given `range(i_c) <= U`. -/
def nbhdSecAux {k : Type u} [Field k] (X : Sm k) (U : CylNbhd X) (c : k)
    (hc : Set.range (cylSection X c).base ⊆ U.1) : X ⟶ nbhdObj X U :=
  ObjectProperty.homMk
    (Over.homMk (openLift U.1 (cylSection X c) hc)
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ cylHom X)
          (@IsOpenImmersion.lift_fac _ _ _ U.1.ι (cylSection X c)
            (Scheme.Opens.instIsOpenImmersionι U.1) _)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ X.obj.hom) (pullback.lift_fst _ _ _)).trans
              (Category.id_comp _))))))

/-- Pullback of `U : CylNbhd X` along `(f x id) : Y x_k A^1_k -> X x_k A^1_k`. -/
def nbhdPreimage {k : Type u} [Field k] {Y X : Sm k} (f : Y ⟶ X) (U : CylNbhd X) :
    CylNbhd Y :=
  let hcomm : ∀ c : k, cylSection Y c ≫ cylSchemeMap f = f.hom.left ≫ cylSection X c :=
    fun c => pullback.hom_ext
      ((Category.assoc _ _ _).trans
        ((congrArg _ (pullback.lift_fst _ _ _)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ f.hom.left) (pullback.lift_fst _ _ _)).trans
              ((Category.id_comp _).trans
                (((congrArg (f.hom.left ≫ ·) (pullback.lift_fst _ _ _)).trans
                  (Category.comp_id _)).symm.trans (Category.assoc _ _ _).symm))))))
      ((Category.assoc _ _ _).trans
        ((congrArg _ (pullback.lift_snd _ _ _)).trans
          ((pullback.lift_snd _ _ _).trans
            ((congrArg (· ≫ affineLinePoint k c) (Over.w f.hom).symm).trans
              ((Category.assoc _ _ _).trans
                ((congrArg (f.hom.left ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
                  (Category.assoc _ _ _).symm))))))
  ⟨(TopologicalSpace.Opens.map (cylSchemeMap f).base).obj U.1,
    fun _ ⟨y, hy⟩ => hy ▸ U.2.1 ⟨f.hom.left.base y,
      congrFun (congrArg (fun g => g.base) (hcomm 0)).symm y⟩,
    fun _ ⟨y, hy⟩ => hy ▸ U.2.2 ⟨f.hom.left.base y,
      congrFun (congrArg (fun g => g.base) (hcomm 1)).symm y⟩⟩

/-- Induced morphism `(f x id)^{-1}(U) -> U` in `Sm/k`. -/
def nbhdMap {k : Type u} [Field k] {Y X : Sm k} (f : Y ⟶ X) (U : CylNbhd X) :
    nbhdObj Y (nbhdPreimage f U) ⟶ nbhdObj X U :=
  let g := (nbhdPreimage f U).1.ι ≫ cylSchemeMap f
  ObjectProperty.homMk
    (Over.homMk (openLift U.1 g fun _ ⟨z, hz⟩ => hz ▸ z.2)
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ cylHom X)
          (@IsOpenImmersion.lift_fac _ _ _ U.1.ι g
            (Scheme.Opens.instIsOpenImmersionι U.1) _)).trans
          ((Category.assoc _ _ _).trans
            (congrArg ((nbhdPreimage f U).1.ι ≫ ·)
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ X.obj.hom) (pullback.lift_fst _ _ _)).trans
                  ((Category.assoc _ _ _).trans
                    (congrArg _ (Over.w f.hom))))))))))

/-- Diagram `U |-> F(U)` indexed by `(CylNbhd X)^op` for `F : (Sm/k)^op -> Ab`. -/
def cylDiagram {k : Type u} [Field k] (F : AbPresheaf k) (X : Sm k) :
    (CylNbhd X)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj U := F.obj (op (nbhdObj X U.unop))
  map h := F.map (nbhdIncl (leOfHom h.unop)).op
  map_id U := (congrArg (fun g : nbhdObj X U.unop ⟶ nbhdObj X U.unop => F.map g.op)
    (ObjectProperty.hom_ext _
      (Over.OverMorphism.ext ((cylScheme X).homOfLE_rfl U.unop.1)))).trans
    (F.map_id _)
  map_comp {U _ W} f g :=
    let heq : nbhdIncl (leOfHom (f ≫ g).unop) =
        nbhdIncl (leOfHom g.unop) ≫ nbhdIncl (leOfHom f.unop) :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        ((cylScheme X).homOfLE_homOfLE (leOfHom g.unop) (leOfHom f.unop)).symm)
    (congrArg (fun m : nbhdObj X W.unop ⟶ nbhdObj X U.unop => F.map m.op) heq).trans
      (F.map_comp (nbhdIncl (leOfHom f.unop)).op (nbhdIncl (leOfHom g.unop)).op)

/-- The presheaf `C(F)(X) = colim_{X x {0, 1} <= U <= X x_k A^1_k} F(U)`. -/
def ratCyl {k : Type u} [Field k] (F : AbPresheaf k) : AbPresheaf k where
  obj X := colimit (cylDiagram F X.unop)
  map {X Y} f := colimit.desc (cylDiagram F X.unop)
    (Cocone.mk (colimit (cylDiagram F Y.unop))
      { app := fun U =>
          F.map (nbhdMap f.unop U.unop).op ≫
            colimit.ι (cylDiagram F Y.unop) (op (nbhdPreimage f.unop U.unop))
        naturality := fun {U V} h =>
          let hle : V.unop ≤ U.unop := leOfHom h.unop
          let hleY : nbhdPreimage f.unop V.unop ≤ nbhdPreimage f.unop U.unop :=
            fun _ hz => hle hz
          let hsq : nbhdIncl hleY ≫ nbhdMap f.unop U.unop =
              nbhdMap f.unop V.unop ≫ nbhdIncl hle :=
            let q1 : (nbhdMap f.unop U.unop).hom.left ≫ U.unop.1.ι =
                (nbhdPreimage f.unop U.unop).1.ι ≫ cylSchemeMap f.unop :=
              IsOpenImmersion.lift_fac
                (H := Scheme.Opens.instIsOpenImmersionι U.unop.1) U.unop.1.ι
                ((nbhdPreimage f.unop U.unop).1.ι ≫ cylSchemeMap f.unop) _
            let q2 : (nbhdMap f.unop V.unop).hom.left ≫ V.unop.1.ι =
                (nbhdPreimage f.unop V.unop).1.ι ≫ cylSchemeMap f.unop :=
              IsOpenImmersion.lift_fac
                (H := Scheme.Opens.instIsOpenImmersionι V.unop.1) V.unop.1.ι
                ((nbhdPreimage f.unop V.unop).1.ι ≫ cylSchemeMap f.unop) _
            ObjectProperty.hom_ext _ (Over.OverMorphism.ext
              ((cancel_mono (f := U.unop.1.ι) |>.mp)
                ((Category.assoc _ _ _).trans
                  ((congrArg _ q1).trans
                    ((Category.assoc _ _ _).symm.trans
                      ((congrArg (· ≫ cylSchemeMap f.unop)
                        ((cylScheme Y.unop).homOfLE_ι hleY)).trans
                        (q2.symm.trans
                          ((congrArg _ ((cylScheme X.unop).homOfLE_ι hle).symm).trans
                            (Category.assoc _ _ _).symm))))))))
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) ((F.map_comp _ _).symm.trans
              ((congrArg (fun m => F.map m.op) hsq.symm).trans (F.map_comp _ _)))).trans
              ((Category.assoc _ _ _).trans
                (congrArg _
                  (colimit.w (cylDiagram F Y.unop) (homOfLE hleY).op))))).trans
            (Category.comp_id _).symm })
  map_id X := colimit.hom_ext fun U =>
    let hcm : cylSchemeMap (𝟙 X.unop) = 𝟙 (cylScheme X.unop) :=
      pullback.hom_ext
        ((pullback.lift_fst _ _ _).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm))
        ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)
    let hle : nbhdPreimage (𝟙 X.unop) U.unop ≤ U.unop :=
      fun z hz => Set.mem_of_eq_of_mem (congrFun (congrArg (fun g => g.base) hcm) z).symm hz
    let hfac : nbhdMap (𝟙 X.unop) U.unop = nbhdIncl hle :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        ((cancel_mono (f := U.unop.1.ι) |>.mp)
          ((IsOpenImmersion.lift_fac
                      (H := Scheme.Opens.instIsOpenImmersionι U.unop.1) U.unop.1.ι
            ((nbhdPreimage (𝟙 X.unop) U.unop).1.ι ≫ cylSchemeMap (𝟙 X.unop)) _).trans
            ((congrArg _ hcm).trans
              ((Category.comp_id _).trans ((cylScheme X.unop).homOfLE_ι hle).symm)))))
    (colimit.ι_desc _ _).trans
      (((congrArg (· ≫ _) (congrArg (fun m => F.map m.op) hfac)).trans
        (colimit.w (cylDiagram F X.unop) (homOfLE hle).op)).trans
        (Category.comp_id _).symm)
  map_comp {X Y Z} f g := colimit.hom_ext fun U =>
    let hcm : cylSchemeMap (g.unop ≫ f.unop) = cylSchemeMap g.unop ≫ cylSchemeMap f.unop :=
      pullback.hom_ext
        ((pullback.lift_fst _ _ _).trans
          ((Category.assoc _ _ _).trans
            ((congrArg _ (pullback.lift_fst _ _ _)).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ f.unop.hom.left) (pullback.lift_fst _ _ _)).trans
                  (Category.assoc _ _ _))))).symm)
        ((pullback.lift_snd _ _ _).trans
          ((Category.assoc _ _ _).trans
            ((congrArg _ (pullback.lift_snd _ _ _)).trans
              (pullback.lift_snd _ _ _))).symm)
    let hle : nbhdPreimage (g.unop ≫ f.unop) U.unop ≤
        nbhdPreimage g.unop (nbhdPreimage f.unop U.unop) :=
      fun z hz => Set.mem_of_eq_of_mem (s := (U.unop.1 : Set (cylScheme X.unop)))
        (congrFun (congrArg (fun m => m.base) hcm) z).symm hz
    let W := nbhdPreimage f.unop U.unop
    let V1 := nbhdPreimage g.unop W
    let V2 := nbhdPreimage (g.unop ≫ f.unop) U.unop
    let m1 : (nbhdIncl hle).hom.left ≫ V1.1.ι = V2.1.ι := (cylScheme Z.unop).homOfLE_ι hle
    let m2 : (nbhdMap g.unop W).hom.left ≫ W.1.ι = V1.1.ι ≫ cylSchemeMap g.unop :=
      IsOpenImmersion.lift_fac (H := Scheme.Opens.instIsOpenImmersionι W.1)
        W.1.ι (V1.1.ι ≫ cylSchemeMap g.unop) _
    let m3 : (nbhdMap f.unop U.unop).hom.left ≫ U.unop.1.ι =
        W.1.ι ≫ cylSchemeMap f.unop :=
      IsOpenImmersion.lift_fac (H := Scheme.Opens.instIsOpenImmersionι U.unop.1)
        U.unop.1.ι (W.1.ι ≫ cylSchemeMap f.unop) _
    let m0 : (nbhdMap (g.unop ≫ f.unop) U.unop).hom.left ≫ U.unop.1.ι =
        V2.1.ι ≫ cylSchemeMap (g.unop ≫ f.unop) :=
      IsOpenImmersion.lift_fac (H := Scheme.Opens.instIsOpenImmersionι U.unop.1)
        U.unop.1.ι (V2.1.ι ≫ cylSchemeMap (g.unop ≫ f.unop)) _
    let hrhs : ((nbhdIncl hle).hom.left ≫ (nbhdMap g.unop W).hom.left ≫
          (nbhdMap f.unop U.unop).hom.left) ≫ U.unop.1.ι =
        V2.1.ι ≫ cylSchemeMap g.unop ≫ cylSchemeMap f.unop :=
      (Category.assoc _ _ _).trans
        ((congrArg _ ((Category.assoc _ _ _).trans
          ((congrArg _ m3).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ cylSchemeMap f.unop) m2).trans
                (Category.assoc _ _ _)))))).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ cylSchemeMap g.unop ≫ cylSchemeMap f.unop) m1)))
    let hfac : nbhdMap (g.unop ≫ f.unop) U.unop =
        nbhdIncl hle ≫ nbhdMap g.unop W ≫ nbhdMap f.unop U.unop :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        ((cancel_mono (f := U.unop.1.ι) |>.mp)
          ((m0.trans (congrArg _ hcm)).trans hrhs.symm)))
    (colimit.ι_desc _ _).trans
      (((congrArg (· ≫ _) ((congrArg (fun m => F.map m.op) hfac).trans
        ((F.map_comp _ _).trans (congrArg (· ≫ _) (F.map_comp _ _))))).trans
        ((Category.assoc _ _ _).trans
          ((Category.assoc _ _ _).trans
            (congrArg _ (congrArg _
              (colimit.w (cylDiagram F Z.unop) (homOfLE hle).op)))))).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ _) (colimit.ι_desc (F := cylDiagram F X.unop) _ U)).trans
            ((Category.assoc _ _ _).trans
              (congrArg _ (colimit.ι_desc (F := cylDiagram F Y.unop) _ (op W)))))).symm)

/-- Pullback morphism `i_c^* : C(F) -> F` along `X x {c}` for a section lying in all `U`. -/
def pullAt {k : Type u} [Field k] (F : AbPresheaf k) (c : k)
    (hc : ∀ (X : Sm k) (U : CylNbhd X), Set.range (cylSection X c).base ⊆ U.1) :
    ratCyl F ⟶ F where
  app X := colimit.desc (cylDiagram F X.unop)
    (Cocone.mk (F.obj X)
      { app := fun U => F.map (nbhdSecAux X.unop U.unop c (hc X.unop U.unop)).op
        naturality := fun {U V} h =>
          let hfac : nbhdSecAux X.unop V.unop c (hc X.unop V.unop) ≫
              nbhdIncl (leOfHom h.unop) =
              nbhdSecAux X.unop U.unop c (hc X.unop U.unop) :=
            ObjectProperty.hom_ext _ (Over.OverMorphism.ext
              ((cancel_mono (f := U.unop.1.ι) |>.mp)
                ((Category.assoc _ _ _).trans
                  ((congrArg _ ((cylScheme X.unop).homOfLE_ι (leOfHom h.unop))).trans
                    ((IsOpenImmersion.lift_fac
                      (H := Scheme.Opens.instIsOpenImmersionι V.unop.1)
                      V.unop.1.ι (cylSection X.unop c) _).trans
                      (IsOpenImmersion.lift_fac
                      (H := Scheme.Opens.instIsOpenImmersionι U.unop.1) U.unop.1.ι
                        (cylSection X.unop c) _).symm)))))
          (Category.comp_id _).trans
            ((F.map_comp _ _).symm.trans (congrArg (fun m => F.map m.op) hfac)) })
  naturality {X Y} f := colimit.hom_ext fun U =>
    let W := nbhdPreimage f.unop U.unop
    let s1 : (nbhdMap f.unop U.unop).hom.left ≫ U.unop.1.ι =
        W.1.ι ≫ cylSchemeMap f.unop :=
      IsOpenImmersion.lift_fac (H := Scheme.Opens.instIsOpenImmersionι U.unop.1)
        U.unop.1.ι (W.1.ι ≫ cylSchemeMap f.unop) _
    let s2 : (nbhdSecAux Y.unop W c (hc Y.unop W)).hom.left ≫ W.1.ι =
        cylSection Y.unop c :=
      IsOpenImmersion.lift_fac (H := Scheme.Opens.instIsOpenImmersionι W.1)
        W.1.ι (cylSection Y.unop c) _
    let s3 : (nbhdSecAux X.unop U.unop c (hc X.unop U.unop)).hom.left ≫ U.unop.1.ι =
        cylSection X.unop c :=
      IsOpenImmersion.lift_fac (H := Scheme.Opens.instIsOpenImmersionι U.unop.1)
        U.unop.1.ι (cylSection X.unop c) _
    let sc : cylSection Y.unop c ≫ cylSchemeMap f.unop =
        f.unop.hom.left ≫ cylSection X.unop c :=
      pullback.hom_ext
        ((Category.assoc _ _ _).trans
          ((congrArg _ (pullback.lift_fst _ _ _)).trans
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ f.unop.hom.left) (pullback.lift_fst _ _ _)).trans
                ((Category.id_comp _).trans
                  ((Category.comp_id _).symm.trans
                    ((congrArg (f.unop.hom.left ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
                      (Category.assoc _ _ _).symm)))))))
        ((Category.assoc _ _ _).trans
          ((congrArg _ (pullback.lift_snd _ _ _)).trans
            ((pullback.lift_snd _ _ _).trans
              ((congrArg (· ≫ affineLinePoint k c) (Over.w f.unop.hom).symm).trans
                ((Category.assoc _ _ _).trans
                  ((congrArg (f.unop.hom.left ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
                    (Category.assoc _ _ _).symm))))))
    let hsq : nbhdSecAux Y.unop W c (hc Y.unop W) ≫ nbhdMap f.unop U.unop =
        f.unop ≫ nbhdSecAux X.unop U.unop c (hc X.unop U.unop) :=
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext
        ((cancel_mono (f := U.unop.1.ι) |>.mp)
          ((Category.assoc _ _ _).trans
            ((congrArg _ s1).trans
              ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ cylSchemeMap f.unop) s2).trans
                  (sc.trans ((congrArg (f.unop.hom.left ≫ ·) s3.symm).trans
                    (Category.assoc _ _ _).symm))))))))
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (colimit.ι_desc (F := cylDiagram F X.unop) _ U)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg _ (colimit.ι_desc (F := cylDiagram F Y.unop) _ (op W))).trans
            ((F.map_comp _ _).symm.trans
              ((congrArg (fun m => F.map m.op) hsq).trans (F.map_comp _ _))))))).trans
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ F.map f) (colimit.ι_desc (F := cylDiagram F X.unop) _ U))).symm

/-- Pullback morphism `i_0^* : C(F) -> F` along the zero section `X x {0}`. -/
def pull0 {k : Type u} [Field k] (F : AbPresheaf k) : ratCyl F ⟶ F :=
  pullAt F 0 fun _ U => U.2.1

/-- Pullback morphism `i_1^* : C(F) -> F` along the unit section `X x {1}`. -/
def pull1 {k : Type u} [Field k] (F : AbPresheaf k) : ratCyl F ⟶ F :=
  pullAt F 1 fun _ U => U.2.2

/-- A presheaf `F : (Sm/k)^op -> Ab` is rationally contractible if there exists a morphism
`h : F -> C(F)` such that `i_1^* o h = id_F` and `i_0^* o h = 0`. -/
def IsRationallyContractible {k : Type u} [Field k] (F : AbPresheaf k) : Prop :=
  ∃ h : F ⟶ ratCyl F, h ≫ pull1 F = 𝟙 F ∧ h ≫ pull0 F = 0

/-- Every rationally contractible presheaf of abelian groups on `Sm/k` embeds into a rationally
contractible injective presheaf and admits an injective resolution whose terms are all rationally
contractible. -/
theorem main :
    ∀ (k : Type u) [Field k] (F : AbPresheaf k), IsRationallyContractible F →
      (∃ (I : AbPresheaf k) (ι : F ⟶ I),
        Mono ι ∧ Injective I ∧ IsRationallyContractible I) ∧
      (∃ R : InjectiveResolution F,
        ∀ n : ℕ, IsRationallyContractible (R.cocomplex.X n)) := by
  sorry

end

end OMA.S_mo_401099
