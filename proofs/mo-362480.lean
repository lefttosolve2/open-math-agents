import OMAStatements.S_mo_362480
import Mathlib

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TopologicalSpace

namespace Mo362480Disproof

open OMA.S_mo_362480

/-- For any scheme morphism `f : X ⟶ Y`, `Opens.map f.base : Y.Opens ⥤ X.Opens` is a final
functor because `(Opens.map f.base).obj ⊤ = ⊤` is terminal in `X.Opens`. -/
lemma opensMap_final {X Y : Scheme.{0}} (f : X ⟶ Y) : (Opens.map f.base).Final := by
  refine ⟨fun V => ?_⟩
  have hne : Nonempty (StructuredArrow V (Opens.map f.base)) :=
    ⟨StructuredArrow.mk (Y := (⊤ : Y.Opens)) (homOfLE le_top)⟩
  refine zigzag_isConnected fun A B => ?_
  let T : StructuredArrow V (Opens.map f.base) :=
    StructuredArrow.mk (Y := (⊤ : Y.Opens)) (homOfLE le_top)
  have toT : ∀ Z : StructuredArrow V (Opens.map f.base), Nonempty (Z ⟶ T) := fun Z =>
    ⟨StructuredArrow.homMk (homOfLE (le_top : Z.right ≤ ⊤)) rfl⟩
  exact Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (Zag.of_hom (toT A).some))
    (Relation.ReflTransGen.single (Zag.of_inv (toT B).some))

/-- The structure sheaf `𝒪_X` as an object of `X.Modules`. -/
noncomputable abbrev unitMod (X : Scheme.{0}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

abbrev toR {X : Scheme.{0}} {U : X.Opensᵒᵖ} (a : (unitMod X).val.obj U) :
    X.ringCatSheaf.obj.obj U := a

abbrev fromR {X : Scheme.{0}} {U : X.Opensᵒᵖ} (a : X.ringCatSheaf.obj.obj U) :
    (unitMod X).val.obj U := a

/-- Canonical global unit section `1 ∈ Γ(𝒪_X, -)`. -/
noncomputable def oneSection (X : Scheme.{0}) : (unitMod X).sections :=
  (unitMod X).unitHomEquiv (𝟙 (unitMod X))

lemma oneSection_val (X : Scheme.{0}) (U : X.Opens) :
    (oneSection X).val (op U) = (1 : X.ringCatSheaf.obj.obj (op U)) := rfl

/-- Underlying presheaf of rings `X.presheaf ⋙ forget₂ CommRingCat RingCat` (carries the
`MonoidalCategory` instance on `PresheafOfModules`). -/
noncomputable abbrev pRing (X : Scheme.{0}) : X.Opensᵒᵖ ⥤ RingCat.{0} :=
  X.presheaf ⋙ forget₂ CommRingCat RingCat

/-- Canonical pullback isomorphism `f^* 𝒪_Y ≅ 𝒪_X` for any scheme morphism `f : X ⟶ Y`. -/
noncomputable def pullbackUnitIso {X Y : Scheme.{0}} (f : X ⟶ Y) :
    (Scheme.Modules.pullback f).obj (unitMod Y) ≅ unitMod X := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have : (SheafOfModules.pushforward.{0} f.toRingCatSheafHom).IsRightAdjoint :=
    adj.isRightAdjoint
  have hfin : (Opens.map f.base).Final := opensMap_final f
  let h : (Scheme.Modules.pullback f).obj (unitMod Y) ⟶ unitMod X :=
    (adj.homEquiv (unitMod Y) (unitMod X)).symm
      (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
  have hiso : IsIso h := by
    rw [isIso_iff_coyoneda_map_bijective]
    intro M
    have hbij : Function.Bijective (fun g : unitMod X ⟶ M => h ≫ g) := by
      have he1 := (adj.homEquiv (unitMod Y) M).bijective
      have he2 := (SheafOfModules.bijective_pushforwardSections f.toRingCatSheafHom M).comp
        (M.unitHomEquiv).bijective
      have he3 := (((Scheme.Modules.pushforward f).obj M).unitHomEquiv).bijective
      have hcomp : ((fun k => ((Scheme.Modules.pushforward f).obj M).unitHomEquiv k) ∘
          (adj.homEquiv (unitMod Y) M)) ∘ (fun g : unitMod X ⟶ M => h ≫ g) =
          SheafOfModules.pushforwardSections f.toRingCatSheafHom ∘ M.unitHomEquiv := by
        funext g
        refine (congr_arg (((Scheme.Modules.pushforward f).obj M).unitHomEquiv) ?_).trans
          (SheafOfModules.pushforwardSections_unitHomEquiv f.toRingCatSheafHom g).symm
        refine (Adjunction.homEquiv_naturality_right adj h g).trans ?_
        exact congr_arg (· ≫ (Scheme.Modules.pushforward f).map g)
          ((adj.homEquiv (unitMod Y) (unitMod X)).apply_symm_apply _)
      exact ((he3.comp he1).of_comp_iff' _).mp (hcomp.symm ▸ he2)
    exact hbij
  exact @asIso _ _ _ _ h hiso

lemma pullbackUnitIso_hom_pullbackSection {X Y : Scheme.{0}} (f : X ⟶ Y)
    (U : Y.Opens) (s : (unitMod Y).val.obj (op U)) :
    (pullbackUnitIso f).hom.val.app (op (f ⁻¹ᵁ U)) (pullbackSection f (unitMod Y) U s) =
      f.toRingCatSheafHom.hom.app (op U) s := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  have h1 : adj.unit.app (unitMod Y) ≫ (Scheme.Modules.pushforward f).map (pullbackUnitIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom :=
    (adj.homEquiv (unitMod Y) (unitMod X)).apply_symm_apply _
  exact congr_arg (fun m : unitMod Y ⟶ (Scheme.Modules.pushforward f).obj (unitMod X) =>
    m.val.app (op U) s) h1

/-- Canonical isomorphism `𝒪_X^⊕1 ≅ 𝒪_X`. -/
noncomputable def freeOneIsoUnit (X : Scheme.{0}) : freeMod X 1 ≅ unitMod X where
  hom := (unitMod X).freeHomEquiv.symm (fun _ => oneSection X)
  inv := SheafOfModules.ιFree (0 : Fin 1)
  hom_inv_id := by
    refine Limits.Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (Fin 1)) _ _ fun i => ?_
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change (SheafOfModules.ιFree (0 : Fin 1) ≫
      (unitMod X).freeHomEquiv.symm (fun _ : Fin 1 => oneSection X)) ≫
      SheafOfModules.ιFree (0 : Fin 1) =
      SheafOfModules.ιFree (0 : Fin 1) ≫ 𝟙 (freeMod X 1)
    have hinv : SheafOfModules.ιFree (0 : Fin 1) ≫
        (unitMod X).freeHomEquiv.symm (fun _ : Fin 1 => oneSection X) = 𝟙 (unitMod X) := by
      have h := (unitMod X).unitHomEquiv_symm_freeHomEquiv_apply
        ((unitMod X).freeHomEquiv.symm (fun _ : Fin 1 => oneSection X)) 0
      rw [Equiv.apply_symm_apply] at h
      exact h.symm.trans ((unitMod X).unitHomEquiv.symm_apply_apply (𝟙 (unitMod X)))
    exact (congr_arg (· ≫ SheafOfModules.ιFree (0 : Fin 1)) hinv).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  inv_hom_id := by
    have h := (unitMod X).unitHomEquiv_symm_freeHomEquiv_apply
      ((unitMod X).freeHomEquiv.symm (fun _ : Fin 1 => oneSection X)) 0
    rw [Equiv.apply_symm_apply] at h
    exact h.symm.trans ((unitMod X).unitHomEquiv.symm_apply_apply (𝟙 (unitMod X)))

/-- `𝒪_X` is a vector bundle of rank `1` (and hence a line bundle) on every scheme `X`. -/
lemma isVectorBundleOfRank_one_unitMod (X : Scheme.{0}) :
    IsVectorBundleOfRank X 1 (unitMod X) := fun _ =>
  ⟨⊤, trivial, ⟨(Scheme.Modules.restrictFunctorIsoPullback (⊤ : X.Opens).ι).app (unitMod X) ≪≫
    pullbackUnitIso (⊤ : X.Opens).ι ≪≫ (freeOneIsoUnit (⊤ : X.Opens).toScheme).symm⟩⟩

/-- Canonical isomorphism `𝒪_X ⊗_{𝒪_X} 𝒪_X ≅ 𝒪_X` multiplying pure tensors. -/
noncomputable def unitTensorPresheafIso (X : Scheme.{0}) :
    tensorPresheaf X (unitMod X) (unitMod X) ≅ (unitMod X).val :=
  @MonoidalCategory.leftUnitor (PresheafOfModules.{0} (pRing X)) _
    (PresheafOfModules.monoidalCategoryStruct (R := X.presheaf))
    (unitMod X).val

noncomputable def tensorUnitIso (X : Scheme.{0}) :
    tensorMod X (unitMod X) (unitMod X) ≅ unitMod X := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let TP := tensorPresheaf X (unitMod X) (unitMod X)
  let ePre : TP ≅ (unitMod X).val := unitTensorPresheafIso X
  let hom : tensorMod X (unitMod X) (unitMod X) ⟶ unitMod X :=
    (adj.homEquiv TP (unitMod X)).symm ePre.hom
  let inv : unitMod X ⟶ tensorMod X (unitMod X) (unitMod X) :=
    ⟨ePre.inv ≫ adj.unit.app TP⟩
  have hunit : (adj.homEquiv TP (unitMod X)) hom = ePre.hom :=
    (adj.homEquiv TP (unitMod X)).apply_symm_apply ePre.hom
  refine { hom := hom, inv := inv, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply (adj.homEquiv TP (tensorMod X (unitMod X) (unitMod X))).injective
    have hl : (adj.homEquiv TP (tensorMod X (unitMod X) (unitMod X))) (hom ≫ inv) =
        adj.unit.app TP := by
      have hu' : adj.unit.app TP ≫ hom.val = ePre.hom := hunit
      have h1 : adj.unit.app TP ≫ (hom.val ≫ inv.val) =
          (adj.unit.app TP ≫ hom.val) ≫ inv.val := (Category.assoc _ _ _).symm
      have h2 : (adj.unit.app TP ≫ hom.val) ≫ inv.val =
          ePre.hom ≫ (ePre.inv ≫ adj.unit.app TP) := congr_arg (· ≫ inv.val) hu'
      have h3 : ePre.hom ≫ (ePre.inv ≫ adj.unit.app TP) = adj.unit.app TP :=
        ePre.hom_inv_id_assoc (adj.unit.app TP)
      exact h1.trans (h2.trans h3)
    have hr : (adj.homEquiv TP (tensorMod X (unitMod X) (unitMod X))) (𝟙 _) =
        adj.unit.app TP := Category.comp_id (adj.unit.app TP)
    exact hl.trans hr.symm
  · apply SheafOfModules.hom_ext
    have hu' : adj.unit.app TP ≫ hom.val = ePre.hom := hunit
    exact (Category.assoc ePre.inv (adj.unit.app TP) hom.val).trans
      ((congr_arg (ePre.inv ≫ ·) hu').trans ePre.inv_hom_id)

lemma tensorUnitIso_hom_section (X : Scheme.{0}) (U : X.Opens)
    (a b : X.ringCatSheaf.obj.obj (op U)) :
    (tensorUnitIso X).hom.val.app (op U)
      (tensorSection X (unitMod X) (unitMod X) U a b) = a * b := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  let TP := tensorPresheaf X (unitMod X) (unitMod X)
  have h1 : adj.unit.app TP ≫ (tensorUnitIso X).hom.val = (unitTensorPresheafIso X).hom :=
    (adj.homEquiv TP (unitMod X)).apply_symm_apply (unitTensorPresheafIso X).hom
  have h2 := congr_arg
    (fun m : TP ⟶ (unitMod X).val => m.app (op U) (a ⊗ₜ[(pRing X).obj (op U)] b)) h1
  exact h2.trans (ModuleCat.MonoidalCategory.leftUnitor_hom_apply
    (R := (pRing X).obj (op U)) (M := (unitMod X).val.obj (op U)) a b)

lemma tensorUnitIso_inv_apply (X : Scheme.{0}) (U : X.Opens)
    (a : X.ringCatSheaf.obj.obj (op U)) :
    (tensorUnitIso X).inv.val.app (op U) a =
      tensorSection X (unitMod X) (unitMod X) U (1 : X.ringCatSheaf.obj.obj (op U)) a := by
  change ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (tensorPresheaf X (unitMod X) (unitMod X))).app (op U)
      (((unitTensorPresheafIso X).inv.app (op U)) a) = _
  exact congr_arg
    (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
      (tensorPresheaf X (unitMod X) (unitMod X))).app (op U))
    (ModuleCat.MonoidalCategory.leftUnitor_inv_apply
      (R := (pRing X).obj (op U)) (M := (unitMod X).val.obj (op U)) a)

lemma tensorModHom_section (X : Scheme.{0}) {M₁ M₂ N₁ N₂ : X.Modules}
    (f₁ : M₁ ⟶ N₁) (f₂ : M₂ ⟶ N₂) (U : X.Opens)
    (m₁ : M₁.val.obj (op U)) (m₂ : M₂.val.obj (op U)) :
    (tensorModHom X f₁ f₂).val.app (op U) (tensorSection X M₁ M₂ U m₁ m₂) =
      tensorSection X N₁ N₂ U (f₁.val.app (op U) m₁) (f₂.val.app (op U) m₂) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  have hnat := adj.unit.naturality
    (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) f₁.val f₂.val)
  exact congr_arg
    (fun k => k.app (op U) (m₁ ⊗ₜ[(pRing X).obj (op U)] m₂)) hnat.symm

/-- Scaling endomorphism of `𝒪_X` by a global section `s ∈ Γ(X, ⊤)`. -/
noncomputable def scaleUnitHom (X : Scheme.{0}) (s : X.ringCatSheaf.obj.obj (op ⊤)) :
    unitMod X ⟶ unitMod X where
  val.app U := ModuleCat.ofHom
    { toFun := fun a => fromR (toR a * X.ringCatSheaf.obj.map (homOfLE le_top : U.unop ⟶ ⊤).op s)
      map_add' := fun a b => add_mul (toR a) (toR b) _
      map_smul' := fun r a => mul_assoc r (toR a) _ }
  val.naturality {U V} i := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
    let ri := (X.ringCatSheaf.obj.map i).hom
    let aR : X.ringCatSheaf.obj.obj U := toR a
    refine (congr_arg (ri aR * ·) ?_).trans (ri.map_mul aR _).symm
    have hfc : X.ringCatSheaf.obj.map (homOfLE le_top : U.unop ⟶ ⊤).op ≫
        X.ringCatSheaf.obj.map i =
        X.ringCatSheaf.obj.map (homOfLE le_top : V.unop ⟶ ⊤).op :=
      (X.ringCatSheaf.obj.map_comp _ _).symm
    exact (congr_arg (fun m => m s) hfc).symm

/-- Scaling automorphism of `𝒪_X` by a global unit `u ∈ Γ(X, ⊤)ˣ`. -/
noncomputable def scaleUnitIso (X : Scheme.{0}) (u : (X.ringCatSheaf.obj.obj (op ⊤))ˣ) :
    unitMod X ≅ unitMod X where
  hom := scaleUnitHom X u.val
  inv := scaleUnitHom X (u⁻¹ : (X.ringCatSheaf.obj.obj (op ⊤))ˣ).val
  hom_inv_id := by
    apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro U; apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; let a0 : X.ringCatSheaf.obj.obj U := toR a
    let r := (X.ringCatSheaf.obj.map (homOfLE le_top : U.unop ⟶ ⊤).op).hom
    change (a0 * r u.val) * r (u⁻¹ : (X.ringCatSheaf.obj.obj (op ⊤))ˣ).val = a0
    rw [mul_assoc, ← r.map_mul, u.mul_inv, r.map_one, mul_one]
  inv_hom_id := by
    apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro U; apply ModuleCat.hom_ext; apply LinearMap.ext; intro a; let a0 : X.ringCatSheaf.obj.obj U := toR a
    let r := (X.ringCatSheaf.obj.map (homOfLE le_top : U.unop ⟶ ⊤).op).hom
    change (a0 * r (u⁻¹ : (X.ringCatSheaf.obj.obj (op ⊤))ˣ).val) * r u.val = a0
    rw [mul_assoc, ← r.map_mul, u.inv_mul, r.map_one, mul_one]

/-- Coordinate projection `p = (1, 0) : 𝒪_X^⊕2 ↠ 𝒪_X`. -/
noncomputable def projTwo (X : Scheme.{0}) : freeMod X 2 ⟶ unitMod X :=
  (unitMod X).freeHomEquiv.symm
    ![oneSection X, (unitMod X).unitHomEquiv (0 : unitMod X ⟶ unitMod X)]

lemma epi_projTwo (X : Scheme.{0}) : Epi (projTwo X) := by
  have hsplit : SheafOfModules.ιFree (0 : Fin 2) ≫ projTwo X = 𝟙 (unitMod X) := by
    have h := (unitMod X).unitHomEquiv_symm_freeHomEquiv_apply (projTwo X) 0
    rw [projTwo, Equiv.apply_symm_apply, Matrix.cons_val_zero] at h
    exact h.symm.trans ((unitMod X).unitHomEquiv.symm_apply_apply (𝟙 (unitMod X)))
  exact @SplitEpi.epi _ _ _ _ (projTwo X) ⟨SheafOfModules.ιFree (0 : Fin 2), hsplit⟩

lemma projTwo_freeBasis (X : Scheme.{0}) (U : X.Opens) (i : Fin 2) :
    (projTwo X).val.app (op U) (freeBasis X 2 i U) =
      if i = 0 then (1 : X.ringCatSheaf.obj.obj (op U)) else 0 := by
  have h : ((unitMod X).freeHomEquiv (projTwo X) i).val (op U) =
      (![oneSection X, (unitMod X).unitHomEquiv (0 : unitMod X ⟶ unitMod X)] i).val (op U) := by
    rw [projTwo, Equiv.apply_symm_apply]
  refine h.trans ?_
  fin_cases i <;> rfl

/-- Determinant isomorphism `θ_u : det(𝒪_X) ≅ 𝒪_X ⊗_{𝒪_X} 𝒪_X` multiplying by `u ∈ Γ(X, ⊤)ˣ`. -/
noncomputable def unitDetIso (X : Scheme.{0}) (u : (X.ringCatSheaf.obj.obj (op ⊤))ˣ) :
    DetIso X 1 (unitMod X) (tensorMod X (unitMod X) (unitMod X)) where
  app U :=
    let uU : X.ringCatSheaf.obj.obj (op U) :=
      X.ringCatSheaf.obj.map (homOfLE le_top : U ⟶ ⊤).op u.val
    { toFun := fun v => (tensorUnitIso X).inv.val.app (op U) (fromR (uU * toR (v 0)))
      map_update_add' := fun v i a b => by
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        let g := ((tensorUnitIso X).inv.val.app (op U)).hom
        let a0 := toR a; let b0 := toR b
        have hu1 : toR (Function.update v 0 (a + b) 0) = a0 + b0 :=
          congr_arg toR (Function.update_self 0 (a + b) v)
        have hu2 : toR (Function.update v 0 a 0) = a0 :=
          congr_arg toR (Function.update_self 0 a v)
        have hu3 : toR (Function.update v 0 b 0) = b0 :=
          congr_arg toR (Function.update_self 0 b v)
        change g (fromR (uU * toR (Function.update v 0 (a + b) 0))) =
          g (fromR (uU * toR (Function.update v 0 a 0))) +
          g (fromR (uU * toR (Function.update v 0 b 0)))
        rw [hu1, hu2, hu3, mul_add uU a0 b0]
        exact g.map_add (fromR (uU * a0)) (fromR (uU * b0))
      map_update_smul' := fun v i r a => by
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        let g := ((tensorUnitIso X).inv.val.app (op U)).hom
        let a0 := toR a
        have hu1 : toR (Function.update v 0 (r • a) 0) = r * a0 :=
          congr_arg toR (Function.update_self 0 (r • a) v)
        have hu2 : toR (Function.update v 0 a 0) = a0 :=
          congr_arg toR (Function.update_self 0 a v)
        change g (fromR (uU * toR (Function.update v 0 (r • a) 0))) =
          r • g (fromR (uU * toR (Function.update v 0 a 0)))
        rw [hu1, hu2]
        have hassoc : fromR (uU * (r * a0)) = r • fromR (uU * a0) := by
          change uU * (r * a0) = r * (uU * a0)
          rw [← mul_assoc, mul_comm uU r, mul_assoc]
        exact (congr_arg g hassoc).trans (g.map_smul r (fromR (uU * a0)))
      map_eq_zero_of_eq' := fun _ i j _ hij => (hij (Subsingleton.elim i j)).elim }
  naturality {U V} i v := by
    let v0 : X.ringCatSheaf.obj.obj (op U) := toR (v 0)
    let ri := (X.ringCatSheaf.obj.map i.op).hom
    have hnat : (tensorUnitIso X).inv.val.app (op V)
          (fromR (ri (X.ringCatSheaf.obj.map (homOfLE le_top : U ⟶ ⊤).op u.val * v0))) =
        (tensorMod X (unitMod X) (unitMod X)).val.map i.op
          ((tensorUnitIso X).inv.val.app (op U)
            (fromR (X.ringCatSheaf.obj.map (homOfLE le_top : U ⟶ ⊤).op u.val * v0))) :=
      congr_arg (fun m => m (fromR (X.ringCatSheaf.obj.map (homOfLE le_top : U ⟶ ⊤).op u.val * v0)))
        ((tensorUnitIso X).inv.val.naturality i.op)
    refine (congr_arg (fun z => (tensorUnitIso X).inv.val.app (op V) (fromR z)) ?_).trans hnat
    change X.ringCatSheaf.obj.map (homOfLE le_top : V ⟶ ⊤).op u.val * ri v0 =
      ri (X.ringCatSheaf.obj.map (homOfLE le_top : U ⟶ ⊤).op u.val * v0)
    refine (congr_arg (· * ri v0) ?_).trans (ri.map_mul _ v0).symm
    have hfc : X.ringCatSheaf.obj.map (homOfLE le_top : U ⟶ ⊤).op ≫ X.ringCatSheaf.obj.map i.op =
        X.ringCatSheaf.obj.map (homOfLE le_top : V ⟶ ⊤).op :=
      (X.ringCatSheaf.obj.map_comp _ _).symm
    exact (congr_arg (fun m => m u.val) hfc).symm
  isLocalIso x := by
    refine ⟨⊤, trivial, fun {U} _ => ?_⟩
    let eScale : (unitMod X).val.obj (op U) ≅ (unitMod X).val.obj (op U) :=
      ((SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso (scaleUnitIso X u))
    let eInv : (unitMod X).val.obj (op U) ≅
        (tensorMod X (unitMod X) (unitMod X)).val.obj (op U) :=
      ((SheafOfModules.evaluation X.ringCatSheaf (op U)).mapIso (tensorUnitIso X)).symm
    let eTot := ModuleCat.exteriorPower.iso₁ ((unitMod X).val.obj (op U)) ≪≫ eScale ≪≫ eInv
    suffices ∀ (φ : ((unitMod X).val.obj (op U)).AlternatingMap
        ((tensorMod X (unitMod X) (unitMod X)).val.obj (op U)) 1),
        (∀ v, φ v = (tensorUnitIso X).inv.val.app (op U)
          (fromR (X.ringCatSheaf.obj.map (homOfLE le_top : U ⟶ ⊤).op u.val * toR (v 0)))) →
        IsIso (ModuleCat.exteriorPower.desc φ) from this _ (fun _ => rfl)
    intro φ hφ
    have heq : ModuleCat.exteriorPower.desc φ = eTot.hom := by
      apply ModuleCat.exteriorPower.hom_ext
      apply AlternatingMap.ext; intro v
      have hmk : ModuleCat.exteriorPower.desc φ (ModuleCat.exteriorPower.mk v) = φ v :=
        ModuleCat.exteriorPower.desc_mk φ v
      have he : eTot.hom (ModuleCat.exteriorPower.mk v) =
          (tensorUnitIso X).inv.val.app (op U)
            (fromR (toR (v 0) * X.ringCatSheaf.obj.map (homOfLE le_top : U ⟶ ⊤).op u.val)) :=
        congr_arg (fun z => (tensorUnitIso X).inv.val.app (op U)
          ((scaleUnitIso X u).hom.val.app (op U) z))
          (ModuleCat.exteriorPower.iso₁_hom_apply (M := (unitMod X).val.obj (op U)) v)
      refine hmk.trans ((hφ v).trans (Eq.trans ?_ he.symm))
      let v0 : X.ringCatSheaf.obj.obj (op U) := toR (v 0)
      exact congr_arg (fun z => (tensorUnitIso X).inv.val.app (op U) (fromR z))
        (mul_comm (X.ringCatSheaf.obj.map (homOfLE le_top : U ⟶ ⊤).op u.val) v0)
    exact heq.symm ▸ (inferInstance : IsIso eTot.hom)

lemma resTop_self (X : Scheme.{0}) (a : X.ringCatSheaf.obj.obj (op ⊤)) :
    X.ringCatSheaf.obj.map (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op a = a :=
  congr_arg (fun m => m a) (X.ringCatSheaf.obj.map_id (op ⊤))

/-- The standard square-determinant datum `(𝒪_X, (1, 0), 𝒪_X, θ_u) ∈ F_{1, 2}(X)`. -/
noncomputable def stdDatum (X : Scheme.{0}) (u : (X.ringCatSheaf.obj.obj (op ⊤))ˣ) :
    SquareDetDatum 1 2 X where
  E := unitMod X
  isVectorBundle_E := isVectorBundleOfRank_one_unitMod X
  p := projTwo X
  epi_p := epi_projTwo X
  L := unitMod X
  isLineBundle_L := isVectorBundleOfRank_one_unitMod X
  θ := unitDetIso X u

/-- If `stdDatum X u₁` and `stdDatum X u₂` are equivalent, then `u₂ / u₁` is a square in `Γ(X, ⊤)`. -/
lemma stdDatum_equiv_imp_sq (X : Scheme.{0}) (u₁ u₂ : (X.ringCatSheaf.obj.obj (op ⊤))ˣ)
    (h : DatumEquiv (stdDatum X u₁) (stdDatum X u₂)) :
    ∃ b : X.ringCatSheaf.obj.obj (op ⊤), u₂.val = u₁.val * (b * b) := by
  obtain ⟨α, β, hp, hθ⟩ := h
  have hα : α.hom = 𝟙 (unitMod X) := by
    have : Epi (projTwo X) := epi_projTwo X
    exact (cancel_epi (projTwo X)).mp (hp.trans (Category.comp_id _).symm)
  let oneT : X.ringCatSheaf.obj.obj (op ⊤) := 1
  let b : X.ringCatSheaf.obj.obj (op ⊤) := β.hom.val.app (op ⊤) oneT
  refine ⟨b, ?_⟩
  have hev := congr_arg ((tensorUnitIso X).hom.val.app (op ⊤))
    (hθ ⊤ (fun _ => oneT))
  have hlhs : (tensorUnitIso X).hom.val.app (op ⊤)
      (((stdDatum X u₂).θ.app ⊤) (fun _ => α.hom.val.app (op ⊤) oneT)) = u₂.val := by
    rw [hα]
    dsimp [stdDatum, unitDetIso]
    have hinv_hom : (tensorUnitIso X).hom.val.app (op ⊤)
        ((tensorUnitIso X).inv.val.app (op ⊤)
          (fromR (X.ringCatSheaf.obj.map (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op u₂.val *
            toR oneT))) =
        fromR (X.ringCatSheaf.obj.map (homOfLE le_top : (⊤ : X.Opens) ⟶ ⊤).op u₂.val *
          toR oneT) :=
      congr_arg (fun m : unitMod X ⟶ unitMod X => m.val.app (op ⊤) _)
        (tensorUnitIso X).inv_hom_id
    exact hinv_hom.trans ((mul_one _).trans (resTop_self X u₂.val))
  have hrhs : (tensorUnitIso X).hom.val.app (op ⊤)
      ((tensorModHom X β.hom β.hom).val.app (op ⊤)
        (((stdDatum X u₁).θ.app ⊤) (fun _ => oneT))) = fromR (u₁.val * (b * b)) := by
    have hu1_top : ((stdDatum X u₁).θ.app ⊤) (fun _ => oneT) =
        tensorSection X (unitMod X) (unitMod X) ⊤ oneT (fromR u₁.val) :=
      (congr_arg (fun z => (tensorUnitIso X).inv.val.app (op ⊤) (fromR z))
        ((mul_one _).trans (resTop_self X u₁.val))).trans
        (tensorUnitIso_inv_apply X ⊤ (fromR u₁.val))
    have htm : (tensorUnitIso X).hom.val.app (op ⊤)
          ((tensorModHom X β.hom β.hom).val.app (op ⊤)
            (((stdDatum X u₁).θ.app ⊤) (fun _ => oneT))) =
        fromR (toR (β.hom.val.app (op ⊤) oneT) * toR (β.hom.val.app (op ⊤) (fromR u₁.val))) :=
      (congr_arg (fun z => (tensorUnitIso X).hom.val.app (op ⊤)
          ((tensorModHom X β.hom β.hom).val.app (op ⊤) z)) hu1_top).trans
        ((congr_arg ((tensorUnitIso X).hom.val.app (op ⊤))
          (tensorModHom_section X β.hom β.hom ⊤ oneT (fromR u₁.val))).trans
          (tensorUnitIso_hom_section X ⊤ _ _))
    refine htm.trans ?_
    have hβu : toR (β.hom.val.app (op ⊤) (fromR u₁.val)) = u₁.val * b := by
      have hm := (β.hom.val.app (op ⊤)).hom.map_smul u₁.val (1 : X.ringCatSheaf.obj.obj (op ⊤))
      have hu1 : u₁.val * (1 : X.ringCatSheaf.obj.obj (op ⊤)) = u₁.val := mul_one u₁.val
      exact (congr_arg (β.hom.val.app (op ⊤)) hu1.symm).trans hm
    exact (congr_arg (fun z => fromR (b * z)) hβu).trans (congr_arg fromR (by ring))
  exact hlhs.symm.trans (hev.trans hrhs)

/-- Conversely, if `u₂ = u₁ * b^2` for a unit `b ∈ Γ(X, ⊤)ˣ`, then `stdDatum X u₁ ~ stdDatum X u₂`. -/
lemma stdDatum_equiv_of_sq (X : Scheme.{0}) (u₁ u₂ b : (X.ringCatSheaf.obj.obj (op ⊤))ˣ)
    (hb : u₂.val = u₁.val * (b.val * b.val)) :
    DatumEquiv (stdDatum X u₁) (stdDatum X u₂) := by
  refine ⟨Iso.refl (unitMod X), scaleUnitIso X b, Category.comp_id _, fun U v => ?_⟩
  have hinj : Function.Injective ((tensorUnitIso X).hom.val.app (op U)) :=
    fun x y hxy =>
      (congr_arg (fun m => m.val.app (op U) x) (tensorUnitIso X).hom_inv_id).symm.trans
        ((congr_arg ((tensorUnitIso X).inv.val.app (op U)) hxy).trans
          (congr_arg (fun m => m.val.app (op U) y) (tensorUnitIso X).hom_inv_id))
  apply hinj
  let res := (X.ringCatSheaf.obj.map (homOfLE le_top : U ⟶ ⊤).op).hom
  have hcancel : ∀ a : (unitMod X).val.obj (op U),
      (tensorUnitIso X).hom.val.app (op U) ((tensorUnitIso X).inv.val.app (op U) a) = a :=
    fun a => congr_arg (fun m : unitMod X ⟶ unitMod X => m.val.app (op U) a)
      (tensorUnitIso X).inv_hom_id
  let v0 : X.ringCatSheaf.obj.obj (op U) := toR (v 0)
  let a1 : (unitMod X).val.obj (op U) := fromR (res u₁.val * v0)
  let a2 : (unitMod X).val.obj (op U) := fromR (res u₂.val * v0)
  let βH := (scaleUnitIso X b).hom
  have hl : (tensorUnitIso X).hom.val.app (op U) (((stdDatum X u₂).θ.app U) v) = a2 :=
    hcancel a2
  have hr : (tensorUnitIso X).hom.val.app (op U)
      ((tensorModHom X βH βH).val.app (op U) (((stdDatum X u₁).θ.app U) v)) =
      fromR (toR (βH.val.app (op U) (fromR 1)) * toR (βH.val.app (op U) a1)) :=
    (congr_arg (fun z => (tensorUnitIso X).hom.val.app (op U)
        ((tensorModHom X βH βH).val.app (op U) z))
      (tensorUnitIso_inv_apply X U a1)).trans
      ((congr_arg ((tensorUnitIso X).hom.val.app (op U))
        (tensorModHom_section X βH βH U (fromR 1) a1)).trans
        (tensorUnitIso_hom_section X U _ _))
  refine hl.trans (Eq.trans ?_ hr.symm)
  change res u₂.val * v0 =
    ((1 : X.ringCatSheaf.obj.obj (op U)) * res b.val) * ((res u₁.val * v0) * res b.val)
  rw [hb, res.map_mul, res.map_mul]
  ring

/-- `DatumEquiv` is an equivalence relation on `SquareDetDatum n r X`. -/
lemma equivalence_datumEquiv (n r : ℕ) (X : Scheme.{0}) :
    Equivalence (@DatumEquiv n r X) where
  refl d := by
    refine ⟨Iso.refl d.E, Iso.refl d.L, Category.comp_id _, fun U v => ?_⟩
    have hid : tensorModHom X (𝟙 d.L) (𝟙 d.L) = 𝟙 (tensorMod X d.L d.L) := by
      unfold tensorModHom
      have hidp : PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) (𝟙 d.L.val) (𝟙 d.L.val) =
          𝟙 (tensorPresheaf X d.L d.L) := by
        refine PresheafOfModules.hom_ext fun W => ?_
        let _ : CommRing (X.ringCatSheaf.obj.obj W) := instCommRingRingCatSheafObj X W.unop
        exact MonoidalCategory.id_tensorHom_id (d.L.val.obj W) (d.L.val.obj W)
      exact (congr_arg _ hidp).trans (CategoryTheory.Functor.map_id _ _)
    exact (congr_arg (fun m => m.val.app (op U) ((d.θ.app U) v)) hid).symm
  symm {d₁ d₂} := by
    rintro ⟨α, β, hp, hθ⟩
    refine ⟨α.symm, β.symm, by rw [← hp, Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id],
      fun U v => ?_⟩
    have hcomp : tensorModHom X β.hom β.hom ≫ tensorModHom X β.inv β.inv =
        𝟙 (tensorMod X d₁.L d₁.L) := by
      let S := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
      have hpre : PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) β.hom.val β.hom.val ≫
          PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) β.inv.val β.inv.val =
          𝟙 (tensorPresheaf X d₁.L d₁.L) := by
        refine PresheafOfModules.hom_ext fun W => ?_
        let _ : CommRing (X.ringCatSheaf.obj.obj W) := instCommRingRingCatSheafObj X W.unop
        have hhi : β.hom.val.app W ≫ β.inv.val.app W = 𝟙 (d₁.L.val.obj W) :=
          congr_arg (fun m : d₁.L ⟶ d₁.L => m.val.app W) β.hom_inv_id
        exact (MonoidalCategory.tensorHom_comp_tensorHom
          (β.hom.val.app W) (β.hom.val.app W) (β.inv.val.app W) (β.inv.val.app W)).trans
          ((congrArg₂ MonoidalCategory.tensorHom hhi hhi).trans
            (MonoidalCategory.id_tensorHom_id (d₁.L.val.obj W) (d₁.L.val.obj W)))
      exact (S.map_comp _ _).symm.trans ((congr_arg S.map hpre).trans (S.map_id _))
    have h1 := congr_arg ((tensorModHom X β.inv β.inv).val.app (op U))
      (hθ U (fun j => α.inv.val.app (op U) (v j)))
    have harg : (fun j => α.hom.val.app (op U) (α.inv.val.app (op U) (v j))) = v := by
      funext j
      exact congr_arg (fun m : d₂.E ⟶ d₂.E => m.val.app (op U) (v j)) α.inv_hom_id
    rw [harg] at h1
    have hrhs := congr_arg (fun m : tensorMod X d₁.L d₁.L ⟶ tensorMod X d₁.L d₁.L =>
      m.val.app (op U) ((d₁.θ.app U) (fun j => α.inv.val.app (op U) (v j)))) hcomp
    exact hrhs.symm.trans h1.symm
  trans {d₁ d₂ d₃} := by
    rintro ⟨α₁, β₁, hp₁, hθ₁⟩ ⟨α₂, β₂, hp₂, hθ₂⟩
    refine ⟨α₁ ≪≫ α₂, β₁ ≪≫ β₂, by rw [Iso.trans_hom, ← Category.assoc, hp₁, hp₂],
      fun U v => ?_⟩
    have hcomp : tensorModHom X (β₁.hom ≫ β₂.hom) (β₁.hom ≫ β₂.hom) =
        tensorModHom X β₁.hom β₁.hom ≫ tensorModHom X β₂.hom β₂.hom := by
      let S := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
      refine (congr_arg S.map ?_).trans (S.map_comp _ _)
      refine PresheafOfModules.hom_ext fun W => ?_
      let _ : CommRing (X.ringCatSheaf.obj.obj W) := instCommRingRingCatSheafObj X W.unop
      exact (MonoidalCategory.tensorHom_comp_tensorHom
        (β₁.hom.val.app W) (β₁.hom.val.app W) (β₂.hom.val.app W) (β₂.hom.val.app W)).symm
    exact (hθ₂ U (fun j => α₁.hom.val.app (op U) (v j))).trans
      ((congr_arg ((tensorModHom X β₂.hom β₂.hom).val.app (op U)) (hθ₁ U v)).trans
        (congr_arg (fun m => m.val.app (op U) ((d₁.θ.app U) v)) hcomp.symm))

/-- Uniqueness of pullback of `[stdDatum Y u]` along a morphism `f : Spec k ⟶ Y` for a field `k`:
any `cX` with `IsPullbackClass f [stdDatum Y u] cX` equals `[stdDatum (Spec k) (f^* u)]`. -/
lemma isPullbackClass_stdDatum_specField {k : Type 0} [Field k] {Y : Scheme.{0}}
    (f : Spec (CommRingCat.of k) ⟶ Y) (u : (Y.ringCatSheaf.obj.obj (op ⊤))ˣ)
    {cX : SquareDetClass 1 2 (Spec (CommRingCat.of k))}
    (hpb : IsPullbackClass f (Quot.mk DatumEquiv (stdDatum Y u)) cX) :
    cX = Quot.mk DatumEquiv (stdDatum (Spec (CommRingCat.of k))
      (Units.map (f.toRingCatSheafHom.hom.app (op ⊤)).hom.toMonoidHom u)) := by
  let X : Scheme.{0} := Spec (CommRingCat.of k)
  let uX : (X.ringCatSheaf.obj.obj (op ⊤))ˣ :=
    Units.map (f.toRingCatSheafHom.hom.app (op ⊤)).hom.toMonoidHom u
  obtain ⟨dY, dX, hdY, hdX, eE, eL, τ, hpX, hτ, hθX⟩ := hpb
  subst hdX
  have heqY : DatumEquiv (stdDatum Y u) dY :=
    (equivalence_datumEquiv 1 2 Y).symm (((equivalence_datumEquiv 1 2 Y).quot_mk_eq_iff _ _).mp hdY)
  obtain ⟨αY, βY, hpY, hθY⟩ := heqY
  refine (((equivalence_datumEquiv 1 2 X).quot_mk_eq_iff _ _).mpr ((equivalence_datumEquiv 1 2 X).symm ?_))
  let eU : (Scheme.Modules.pullback f).obj (unitMod Y) ≅ unitMod X := pullbackUnitIso f
  let αX : unitMod X ≅ dX.E := eU.symm ≪≫ (Scheme.Modules.pullback f).mapIso αY ≪≫ eE
  let βX : unitMod X ≅ dX.L := eU.symm ≪≫ (Scheme.Modules.pullback f).mapIso βY ≪≫ eL
  have hpb_nat : ∀ {M N : Y.Modules} (g : M ⟶ N) (s : M.val.obj (op ⊤)),
      ((Scheme.Modules.pullback f).map g).val.app (op (f ⁻¹ᵁ ⊤)) (pullbackSection f M ⊤ s) =
        pullbackSection f N ⊤ (g.val.app (op ⊤) s) := fun g s => by
    have hnat := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality g
    exact (congr_arg (fun m => m.val.app (op ⊤) s) hnat).symm
  have heU_inv : ∀ r : Y.ringCatSheaf.obj.obj (op ⊤),
      eU.inv.val.app (op (f ⁻¹ᵁ ⊤)) (f.toRingCatSheafHom.hom.app (op ⊤) r) =
        pullbackSection f (unitMod Y) ⊤ r := fun r => by
    rw [← pullbackUnitIso_hom_pullbackSection f ⊤ r]
    exact congr_arg (fun m => m.val.app (op (f ⁻¹ᵁ ⊤)) (pullbackSection f (unitMod Y) ⊤ r))
      eU.hom_inv_id
  -- Check `projTwo X ≫ αX.hom = dX.p`: every open of `Spec k` is either `⊥` (subsingleton ring) or `⊤`!
  have hopen_cases : ∀ U : X.Opens, U = ⊥ ∨ U = ⊤ := fun U => by
    by_cases hne : (U : Set X).Nonempty
    · right
      ext x
      simp only [Opens.coe_top, Set.mem_univ, iff_true]
      obtain ⟨y, hy⟩ := hne
      exact Subsingleton.elim y x ▸ hy
    · left
      ext x
      simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hne ⟨x, hx⟩
  have hbot_eq : ∀ (M : X.Modules) (x y : M.val.obj (op (⊥ : X.Opens))), x = y := fun M x y => by
    have hsub : Subsingleton (X.ringCatSheaf.obj.obj (op (⊥ : X.Opens))) :=
      inferInstanceAs (Subsingleton Γ(X, ⊥))
    have h01 : (0 : X.ringCatSheaf.obj.obj (op (⊥ : X.Opens))) = 1 := Subsingleton.elim 0 1
    have hz : ∀ z : M.val.obj (op (⊥ : X.Opens)), z = 0 := fun z => by
      have h1z := one_smul (X.ringCatSheaf.obj.obj (op (⊥ : X.Opens))) z
      have h0z := zero_smul (X.ringCatSheaf.obj.obj (op (⊥ : X.Opens))) z
      exact h1z.symm.trans ((congr_arg (· • z) h01.symm).trans h0z)
    exact (hz x).trans (hz y).symm
  refine ⟨αX, βX, ?_, ?_⟩
  · apply dX.E.freeHomEquiv.injective
    ext i Uop
    rcases Uop with ⟨U⟩
    rcases hopen_cases U with rfl | rfl
    · exact hbot_eq dX.E _ _
    · change αX.hom.val.app (op (f ⁻¹ᵁ ⊤))
          ((projTwo X).val.app (op (f ⁻¹ᵁ ⊤)) (freeBasis X 2 i (f ⁻¹ᵁ ⊤))) =
        dX.p.val.app (op (f ⁻¹ᵁ ⊤)) (freeBasis X 2 i (f ⁻¹ᵁ ⊤))
      have hp1 : (projTwo X).val.app (op (f ⁻¹ᵁ ⊤)) (freeBasis X 2 i (f ⁻¹ᵁ ⊤)) =
          fromR (f.toRingCatSheafHom.hom.app (op ⊤)
            (toR ((projTwo Y).val.app (op ⊤) (freeBasis Y 2 i ⊤)))) := by
        refine (projTwo_freeBasis X (f ⁻¹ᵁ ⊤) i).trans ?_
        have hp2 := projTwo_freeBasis Y ⊤ i
        have h2' : toR ((projTwo Y).val.app (op ⊤) (freeBasis Y 2 i ⊤)) =
            if i = 0 then (1 : Y.ringCatSheaf.obj.obj (op ⊤)) else 0 := hp2
        rw [h2']
        split_ifs
        · exact ((f.toRingCatSheafHom.hom.app (op ⊤)).hom.map_one).symm
        · exact ((f.toRingCatSheafHom.hom.app (op ⊤)).hom.map_zero).symm
      refine (congr_arg (αX.hom.val.app (op (f ⁻¹ᵁ ⊤))) hp1).trans ?_
      have hstep : αX.hom.val.app (op (f ⁻¹ᵁ ⊤))
          (fromR (f.toRingCatSheafHom.hom.app (op ⊤)
            (toR ((projTwo Y).val.app (op ⊤) (freeBasis Y 2 i ⊤))))) =
          eE.hom.val.app (op (f ⁻¹ᵁ ⊤)) (pullbackSection f dY.E ⊤
            (αY.hom.val.app (op ⊤) ((projTwo Y).val.app (op ⊤) (freeBasis Y 2 i ⊤)))) := by
        exact congr_arg (eE.hom.val.app (op (f ⁻¹ᵁ ⊤)))
          ((congr_arg (((Scheme.Modules.pullback f).map αY.hom).val.app (op (f ⁻¹ᵁ ⊤)))
            (heU_inv _)).trans (hpb_nat αY.hom _))
      have hpY' : αY.hom.val.app (op ⊤) ((projTwo Y).val.app (op ⊤) (freeBasis Y 2 i ⊤)) =
          dY.p.val.app (op ⊤) (freeBasis Y 2 i ⊤) :=
        congr_arg (fun m : freeMod Y 2 ⟶ dY.E => m.val.app (op ⊤) (freeBasis Y 2 i ⊤)) hpY
      exact hstep.trans ((congr_arg (fun z => eE.hom.val.app (op (f ⁻¹ᵁ ⊤))
        (pullbackSection f dY.E ⊤ z)) hpY').trans (hpX ⊤ i))
  · intro U v
    rcases hopen_cases U with rfl | rfl
    · exact hbot_eq (tensorMod X dX.L dX.L) _ _
    · -- Reduce to `v = fun _ => 1` by `Γ(X, ⊤)`-linearity!
      let v0 : X.ringCatSheaf.obj.obj (op (f ⁻¹ᵁ ⊤)) := v 0
      let oneX : (unitMod X).val.obj (op (f ⁻¹ᵁ ⊤)) := (1 : X.ringCatSheaf.obj.obj (op (f ⁻¹ᵁ ⊤)))
      have hv_eq : (v : Fin 1 → (unitMod X).val.obj (op (f ⁻¹ᵁ ⊤))) =
          Function.update (fun _ : Fin 1 => oneX) 0 (v0 • oneX) := by
        funext j
        rw [Subsingleton.elim j 0, Function.update_self]
        exact (mul_one v0).symm
      let oneY : Y.ringCatSheaf.obj.obj (op ⊤) := 1
      have h1 : (dX.θ.app (f ⁻¹ᵁ ⊤)) (fun _ => αX.hom.val.app (op (f ⁻¹ᵁ ⊤)) oneX) =
          (tensorModHom X βX.hom βX.hom).val.app (op (f ⁻¹ᵁ ⊤))
            (((stdDatum X uX).θ.app (f ⁻¹ᵁ ⊤)) (fun _ => oneX)) := by
        have harg : (fun _ : Fin 1 => αX.hom.val.app (op (f ⁻¹ᵁ ⊤)) oneX) =
            (fun _ : Fin 1 => eE.hom.val.app (op (f ⁻¹ᵁ ⊤))
              (pullbackSection f dY.E ⊤ (αY.hom.val.app (op ⊤) oneY))) := by
          funext _
          have hm1 : oneX = fromR (f.toRingCatSheafHom.hom.app (op ⊤) oneY) :=
            ((f.toRingCatSheafHom.hom.app (op ⊤)).hom.map_one).symm
          exact (congr_arg (αX.hom.val.app (op (f ⁻¹ᵁ ⊤))) hm1).trans
            (congr_arg (eE.hom.val.app (op (f ⁻¹ᵁ ⊤)))
              ((congr_arg (((Scheme.Modules.pullback f).map αY.hom).val.app (op (f ⁻¹ᵁ ⊤)))
                (heU_inv oneY)).trans (hpb_nat αY.hom (fromR oneY))))
        have hstep0 : (dX.θ.app (f ⁻¹ᵁ ⊤)) (fun _ => αX.hom.val.app (op (f ⁻¹ᵁ ⊤)) oneX) =
            (tensorModHom X eL.hom eL.hom).val.app (op (f ⁻¹ᵁ ⊤))
              (τ.val.app (op ⊤)
                ((tensorModHom Y βY.hom βY.hom).val.app (op ⊤)
                  (((stdDatum Y u).θ.app ⊤) (fun _ => fromR oneY)))) :=
          (congr_arg (dX.θ.app (f ⁻¹ᵁ ⊤)) harg).trans
            ((hθX ⊤ (fun _ => αY.hom.val.app (op ⊤) (fromR oneY))).trans
              (congr_arg (fun z => (tensorModHom X eL.hom eL.hom).val.app (op (f ⁻¹ᵁ ⊤))
                (τ.val.app (op ⊤) z)) (hθY ⊤ (fun _ => fromR oneY))))
        refine hstep0.trans ?_
        have hthY : ((stdDatum Y u).θ.app ⊤) (fun _ => fromR oneY) =
            tensorSection Y (unitMod Y) (unitMod Y) ⊤ (fromR oneY) (fromR u.val) := by
          have hidY : Y.ringCatSheaf.obj.map (homOfLE le_top : (⊤ : Y.Opens) ⟶ ⊤).op u.val *
              oneY = u.val := (mul_one _).trans (resTop_self Y u.val)
          exact (congr_arg (fun z => (tensorUnitIso Y).inv.val.app (op ⊤) (fromR z)) hidY).trans
            (tensorUnitIso_inv_apply Y ⊤ (fromR u.val))
        have hthX : ((stdDatum X uX).θ.app (f ⁻¹ᵁ ⊤)) (fun _ => oneX) =
            tensorSection X (unitMod X) (unitMod X) (f ⁻¹ᵁ ⊤) oneX (fromR uX.val) := by
          have hidX : X.ringCatSheaf.obj.map (homOfLE le_top : (f ⁻¹ᵁ ⊤ : X.Opens) ⟶ ⊤).op uX.val *
              toR oneX = uX.val := (mul_one _).trans (resTop_self X uX.val)
          exact (congr_arg (fun z => (tensorUnitIso X).inv.val.app (op (f ⁻¹ᵁ ⊤)) (fromR z))
            hidX).trans (tensorUnitIso_inv_apply X (f ⁻¹ᵁ ⊤) (fromR uX.val))
        have hβ1 : eL.hom.val.app (op (f ⁻¹ᵁ ⊤))
            (pullbackSection f dY.L ⊤ (βY.hom.val.app (op ⊤) (fromR oneY))) =
            βX.hom.val.app (op (f ⁻¹ᵁ ⊤)) oneX := by
          have hm1 : oneX = fromR (f.toRingCatSheafHom.hom.app (op ⊤) oneY) :=
            ((f.toRingCatSheafHom.hom.app (op ⊤)).hom.map_one).symm
          symm; refine (congr_arg (βX.hom.val.app (op (f ⁻¹ᵁ ⊤))) hm1).trans ?_
          dsimp only [βX, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
            SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply]
          exact congr_arg (eL.hom.val.app (op (f ⁻¹ᵁ ⊤)))
            ((congr_arg (((Scheme.Modules.pullback f).map βY.hom).val.app (op (f ⁻¹ᵁ ⊤)))
              (heU_inv oneY)).trans (hpb_nat βY.hom (fromR oneY)))
        have hβu : eL.hom.val.app (op (f ⁻¹ᵁ ⊤))
            (pullbackSection f dY.L ⊤ (βY.hom.val.app (op ⊤) (fromR u.val))) =
            βX.hom.val.app (op (f ⁻¹ᵁ ⊤)) (fromR uX.val) := by
          symm
          dsimp only [βX, uX, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
            SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply]
          exact congr_arg (eL.hom.val.app (op (f ⁻¹ᵁ ⊤)))
            ((congr_arg (((Scheme.Modules.pullback f).map βY.hom).val.app (op (f ⁻¹ᵁ ⊤)))
              (heU_inv u.val)).trans (hpb_nat βY.hom (fromR u.val)))
        have hs1 := congr_arg (fun z => (tensorModHom X eL.hom eL.hom).val.app (op (f ⁻¹ᵁ ⊤))
          (τ.val.app (op ⊤) ((tensorModHom Y βY.hom βY.hom).val.app (op ⊤) z))) hthY
        have hs2 := congr_arg (fun z => (tensorModHom X eL.hom eL.hom).val.app (op (f ⁻¹ᵁ ⊤))
          (τ.val.app (op ⊤) z)) (tensorModHom_section Y βY.hom βY.hom ⊤ (fromR oneY) (fromR u.val))
        have hs3 := congr_arg ((tensorModHom X eL.hom eL.hom).val.app (op (f ⁻¹ᵁ ⊤)))
          (hτ ⊤ (βY.hom.val.app (op ⊤) (fromR oneY)) (βY.hom.val.app (op ⊤) (fromR u.val)))
        have hs4 := tensorModHom_section X eL.hom eL.hom (f ⁻¹ᵁ ⊤)
          (pullbackSection f dY.L ⊤ (βY.hom.val.app (op ⊤) (fromR oneY)))
          (pullbackSection f dY.L ⊤ (βY.hom.val.app (op ⊤) (fromR u.val)))
        have hs5 : tensorSection X dX.L dX.L (f ⁻¹ᵁ ⊤)
            (eL.hom.val.app (op (f ⁻¹ᵁ ⊤)) (pullbackSection f dY.L ⊤ (βY.hom.val.app (op ⊤) (fromR oneY))))
            (eL.hom.val.app (op (f ⁻¹ᵁ ⊤)) (pullbackSection f dY.L ⊤ (βY.hom.val.app (op ⊤) (fromR u.val)))) =
            tensorSection X dX.L dX.L (f ⁻¹ᵁ ⊤)
              (βX.hom.val.app (op (f ⁻¹ᵁ ⊤)) oneX)
              (βX.hom.val.app (op (f ⁻¹ᵁ ⊤)) (fromR uX.val)) := by
          rw [hβ1, hβu]
        have hs6 := (tensorModHom_section X βX.hom βX.hom (f ⁻¹ᵁ ⊤) oneX (fromR uX.val)).symm
        have hs7 := (congr_arg ((tensorModHom X βX.hom βX.hom).val.app (op (f ⁻¹ᵁ ⊤))) hthX).symm
        exact hs1.trans (hs2.trans (hs3.trans (hs4.trans (hs5.trans (hs6.trans hs7)))))
      change (dX.θ.app (f ⁻¹ᵁ ⊤)) (fun j => αX.hom.val.app (op (f ⁻¹ᵁ ⊤)) (v j)) =
        (tensorModHom X βX.hom βX.hom).val.app (op (f ⁻¹ᵁ ⊤))
          (((stdDatum X uX).θ.app (f ⁻¹ᵁ ⊤)) v)
      have hlhs : (dX.θ.app (f ⁻¹ᵁ ⊤)) (fun j => αX.hom.val.app (op (f ⁻¹ᵁ ⊤)) (v j)) =
          v0 • (dX.θ.app (f ⁻¹ᵁ ⊤)) (fun _ => αX.hom.val.app (op (f ⁻¹ᵁ ⊤)) oneX) := by
        have hfn : (fun j : Fin 1 => αX.hom.val.app (op (f ⁻¹ᵁ ⊤)) (v j)) =
            Function.update (fun _ : Fin 1 => αX.hom.val.app (op (f ⁻¹ᵁ ⊤)) oneX) 0
              (v0 • αX.hom.val.app (op (f ⁻¹ᵁ ⊤)) oneX) := by
          funext j
          rw [Subsingleton.elim j 0, Function.update_self]
          have hm := (αX.hom.val.app (op (f ⁻¹ᵁ ⊤))).hom.map_smul v0 oneX
          exact (congr_arg (αX.hom.val.app (op (f ⁻¹ᵁ ⊤))) (mul_one v0).symm).trans hm
        refine (congr_arg (dX.θ.app (f ⁻¹ᵁ ⊤)) hfn).trans ?_
        refine ((dX.θ.app (f ⁻¹ᵁ ⊤)).map_update_smul _ 0 v0 _).trans ?_
        exact congr_arg (fun w => v0 • (dX.θ.app (f ⁻¹ᵁ ⊤)) w) (Function.update_eq_self 0 _)
      have hrhs : ((stdDatum X uX).θ.app (f ⁻¹ᵁ ⊤)) v =
          v0 • ((stdDatum X uX).θ.app (f ⁻¹ᵁ ⊤)) (fun _ => oneX) := by
        refine (congr_arg ((stdDatum X uX).θ.app (f ⁻¹ᵁ ⊤)) hv_eq).trans ?_
        refine (((stdDatum X uX).θ.app (f ⁻¹ᵁ ⊤)).map_update_smul _ 0 v0 _).trans ?_
        exact congr_arg (fun w => v0 • ((stdDatum X uX).θ.app (f ⁻¹ᵁ ⊤)) w)
          (Function.update_eq_self 0 _)
      rw [hlhs, hrhs]
      exact (congr_arg (v0 • ·) h1).trans
        (((tensorModHom X βX.hom βX.hom).val.app (op (f ⁻¹ᵁ ⊤))).hom.map_smul v0 _).symm

/-- Base change `π : Spec ℂ ⟶ Spec ℝ` is an epimorphism in `Scheme.{0}`: any two morphisms
`g₁, g₂ : Spec ℝ ⟶ M` with `π ≫ g₁ = π ≫ g₂` are equal. -/
lemma spec_ofReal_epi {M : Scheme.{0}}
    (g₁ g₂ : Spec (CommRingCat.of ℝ) ⟶ M)
    (h : Spec.map (CommRingCat.ofHom Complex.ofRealHom) ≫ g₁ =
      Spec.map (CommRingCat.ofHom Complex.ofRealHom) ≫ g₂) :
    g₁ = g₂ := by
  let π : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of ℝ) :=
    Spec.map (CommRingCat.ofHom Complex.ofRealHom)
  let c₀ : Spec (CommRingCat.of ℂ) := ⟨⊥, Ideal.isPrime_bot⟩
  have hpt : g₁ (π c₀) = g₂ (π c₀) :=
    congr_fun (congr_arg (fun m : Spec (CommRingCat.of ℂ) ⟶ M => (m.base : _ → _)) h) c₀
  obtain ⟨V, hV, hmV, _⟩ :=
    Opens.isBasis_iff_nbhd.mp M.isBasis_affineOpens (show g₁ (π c₀) ∈ (⊤ : M.Opens) by trivial)
  have hrange1 : Set.range g₁ ⊆ Set.range (Scheme.Opens.ι V) := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact Subsingleton.elim (π c₀) x ▸ hmV
  have hrange2 : Set.range g₂ ⊆ Set.range (Scheme.Opens.ι V) := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact Subsingleton.elim (π c₀) x ▸ (hpt ▸ hmV)
  have : IsAffine (Scheme.Opens.toScheme V) := hV
  let l₁ : Spec (CommRingCat.of ℝ) ⟶ Spec Γ((Scheme.Opens.toScheme V), ⊤) :=
    IsOpenImmersion.lift (Scheme.Opens.ι V) g₁ hrange1 ≫ (Scheme.Opens.toScheme V).toSpecΓ
  let l₂ : Spec (CommRingCat.of ℝ) ⟶ Spec Γ((Scheme.Opens.toScheme V), ⊤) :=
    IsOpenImmersion.lift (Scheme.Opens.ι V) g₂ hrange2 ≫ (Scheme.Opens.toScheme V).toSpecΓ
  have hret : ∀ (g : Spec (CommRingCat.of ℝ) ⟶ M) (hr : Set.range g ⊆ Set.range (Scheme.Opens.ι V)),
      (IsOpenImmersion.lift (Scheme.Opens.ι V) g hr ≫ (Scheme.Opens.toScheme V).toSpecΓ) ≫
        (inv (Scheme.Opens.toScheme V).toSpecΓ ≫ (Scheme.Opens.ι V)) = g := fun g hr => by
    rw [Category.assoc, IsIso.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
  have hl_eq : π ≫ l₁ = π ≫ l₂ := by
    let ret := inv (Scheme.Opens.toScheme V).toSpecΓ ≫ Scheme.Opens.ι V
    rw [← cancel_mono ret, Category.assoc π l₁ ret, Category.assoc π l₂ ret,
      hret g₁ hrange1, hret g₂ hrange2]
    exact h
  obtain ⟨φ₁, hφ₁⟩ := Spec.map_surjective l₁
  obtain ⟨φ₂, hφ₂⟩ := Spec.map_surjective l₂
  have hcomp : φ₁ ≫ CommRingCat.ofHom Complex.ofRealHom =
      φ₂ ≫ CommRingCat.ofHom Complex.ofRealHom := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hφ₁, hφ₂]
    exact hl_eq
  have hφ : φ₁ = φ₂ := by
    ext a
    exact Complex.ofReal_injective
      (congr_arg (fun m : Γ((Scheme.Opens.toScheme V), ⊤) ⟶ CommRingCat.of ℂ => m.hom a) hcomp)
  have hl12 : l₁ = l₂ := by rw [← hφ₁, ← hφ₂, hφ]
  rw [← hret g₁ hrange1, ← hret g₂ hrange2]
  exact congr_arg (· ≫ (inv (Scheme.Opens.toScheme V).toSpecΓ ≫ (Scheme.Opens.ι V))) hl12

/-- Disproof of MathOverflow 362480: `IsRepresentableByScheme 1 2` is false, because the two
square-determinant quotients `(𝒪, (1, 0), 𝒪, +1)` and `(𝒪, (1, 0), 𝒪, -1)` over `Spec ℝ` are
non-isomorphic (`-1` is not a square in `ℝ`), yet become isomorphic after base change along
`π : Spec ℂ ⟶ Spec ℝ` (`i^2 = -1`), whereas `(π ≫ ·)` is injective on `(Spec ℝ ⟶ M)` for every
scheme `M`. -/
theorem not_representable_one_two : ¬ IsRepresentableByScheme 1 2 := by
  rintro ⟨M, Φ, hbij, hnat⟩
  let Xℝ : Scheme.{0} := Spec (CommRingCat.of ℝ)
  let Xℂ : Scheme.{0} := Spec (CommRingCat.of ℂ)
  let π : Xℂ ⟶ Xℝ := Spec.map (CommRingCat.ofHom Complex.ofRealHom)
  let uPos : (Xℝ.ringCatSheaf.obj.obj (op ⊤))ˣ := 1
  let uNeg : (Xℝ.ringCatSheaf.obj.obj (op ⊤))ˣ := -1
  obtain ⟨g₁, hg₁⟩ := (hbij Xℝ).2 (Quot.mk DatumEquiv (stdDatum Xℝ uPos))
  obtain ⟨g₂, hg₂⟩ := (hbij Xℝ).2 (Quot.mk DatumEquiv (stdDatum Xℝ uNeg))
  have hc1 := hnat π g₁
  rw [hg₁] at hc1
  have hc2 := hnat π g₂
  rw [hg₂] at hc2
  have hΦ1 := isPullbackClass_stdDatum_specField π uPos hc1
  have hΦ2 := isPullbackClass_stdDatum_specField π uNeg hc2
  -- Over `Spec ℂ`, `π^*(1) = 1` and `π^*(-1) = -1 = I^2`, so the two pullbacks coincide!
  let eℂ : ℂ ≃+* Xℂ.ringCatSheaf.obj.obj (op ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.symm
  let iUnit : (Xℂ.ringCatSheaf.obj.obj (op ⊤))ˣ :=
    { val := eℂ Complex.I
      inv := eℂ (-Complex.I)
      val_inv := by rw [← map_mul, mul_neg, Complex.I_mul_I, neg_neg, map_one]
      inv_val := by rw [← map_mul, neg_mul, Complex.I_mul_I, neg_neg, map_one] }
  have heqℂ : DatumEquiv
      (stdDatum Xℂ (Units.map (π.toRingCatSheafHom.hom.app (op ⊤)).hom.toMonoidHom uPos))
      (stdDatum Xℂ (Units.map (π.toRingCatSheafHom.hom.app (op ⊤)).hom.toMonoidHom uNeg)) := by
    refine stdDatum_equiv_of_sq Xℂ _ _ iUnit ?_
    let pHom : Xℝ.ringCatSheaf.obj.obj (op ⊤) →+* Xℂ.ringCatSheaf.obj.obj (op ⊤) :=
      (π.toRingCatSheafHom.hom.app (op ⊤)).hom
    change pHom (-1) = pHom 1 * (eℂ Complex.I * eℂ Complex.I)
    rw [pHom.map_neg, pHom.map_one, one_mul, ← eℂ.map_mul, Complex.I_mul_I, eℂ.map_neg, eℂ.map_one]
  have hΦ12 : Φ Xℂ (π ≫ g₁) = Φ Xℂ (π ≫ g₂) := by
    rw [hΦ1, hΦ2]
    exact ((equivalence_datumEquiv 1 2 Xℂ).quot_mk_eq_iff _ _).mpr heqℂ
  have hg12 : g₁ = g₂ := spec_ofReal_epi g₁ g₂ ((hbij Xℂ).1 hΦ12)
  have hclassℝ : Quot.mk DatumEquiv (stdDatum Xℝ uPos) =
      Quot.mk DatumEquiv (stdDatum Xℝ uNeg) := by
    rw [← hg₁, ← hg₂, hg12]
  have heqℝ : DatumEquiv (stdDatum Xℝ uPos) (stdDatum Xℝ uNeg) :=
    ((equivalence_datumEquiv 1 2 Xℝ).quot_mk_eq_iff _ _).mp hclassℝ
  obtain ⟨b, hb⟩ := stdDatum_equiv_imp_sq Xℝ uPos uNeg heqℝ
  let eℝ : Xℝ.ringCatSheaf.obj.obj (op ⊤) ≃+* ℝ :=
    (Scheme.ΓSpecIso (CommRingCat.of ℝ)).commRingCatIsoToRingEquiv
  have hreal : (-1 : ℝ) = eℝ b * eℝ b := by
    have := congr_arg eℝ hb
    change eℝ (-1) = eℝ (1 * (b * b)) at this
    rwa [map_neg, map_one, one_mul, map_mul] at this
  have hnn : (0 : ℝ) ≤ eℝ b * eℝ b := mul_self_nonneg (eℝ b)
  linarith

theorem disproof : ¬ (∀ (n r : ℕ), 1 ≤ n → n ≤ r → IsRepresentableByScheme n r) :=
  fun h => not_representable_one_two (h 1 2 (le_refl 1) (by norm_num))

end Mo362480Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362480.main) := Mo362480Disproof.disproof
