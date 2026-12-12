import OMAStatements.S_mo_86041
import Mathlib

-- Problem: mo-86041
-- Upstream: https://mathoverflow.net/questions/86041
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_86041

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open CartesianMonoidalCategory Polynomial Opposite
open OMA.S_mo_86041

universe u

noncomputable section

def affineRing {Z : Scheme.{u}} {R : CommRingCat.{u}} (f : Z ⟶ Spec R) :
    R ⟶ Z.presheaf.obj (op ⊤) :=
  (Scheme.ΓSpecIso R).inv ≫ f.appTop

def affineHom {Z : Scheme.{u}} {R : CommRingCat.{u}}
    (f : R ⟶ Z.presheaf.obj (op ⊤)) : Z ⟶ Spec R :=
  (ΓSpec.adjunction.homEquiv Z (op R)) f.op

theorem affineRing_affineHom {Z : Scheme.{u}} {R : CommRingCat.{u}}
    (f : R ⟶ Z.presheaf.obj (op ⊤)) : affineRing (affineHom f) = f :=
  ΓSpecIso_inv_ΓSpec_adjunction_homEquiv f

theorem affineRing_injective {Z : Scheme.{u}} {R : CommRingCat.{u}} :
    Function.Injective (affineRing (Z := Z) (R := R)) := by
  intro f g h
  apply (ΓSpec.adjunction.homEquiv Z (op R)).symm.injective
  apply Quiver.Hom.unop_inj
  change affineRing f = affineRing g
  exact h

theorem affineRing_precomp {W Z : Scheme.{u}} {R : CommRingCat.{u}}
    (f : W ⟶ Z) (g : Z ⟶ Spec R) :
    affineRing (f ≫ g) = affineRing g ≫ f.appTop := by
  rw [affineRing, Scheme.Hom.comp_appTop, ← Category.assoc]
  rfl

theorem affineRing_postcomp {Z : Scheme.{u}} {R T : CommRingCat.{u}}
    (f : Z ⟶ Spec T) (g : R ⟶ T) :
    affineRing (f ≫ Spec.map g) = g ≫ affineRing f := by
  rw [affineRing_precomp, affineRing, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  rfl

variable (k : Type u) [Field k]

abbrev ground := Spec (CommRingCat.of k)
abbrev line := Spec (CommRingCat.of (Polynomial k))
abbrev lineMap : line k ⟶ ground k := Spec.map (CommRingCat.ofHom Polynomial.C)
abbrev lineOver : Over (ground k) := Over.mk (lineMap k)

def lineVal {Z : Scheme.{u}} (f : Z ⟶ line k) : Z.presheaf.obj (op ⊤) :=
  affineRing f Polynomial.X

theorem lineVal_precomp {W Z : Scheme.{u}} (f : W ⟶ Z) (g : Z ⟶ line k) :
    lineVal k (f ≫ g) = f.appTop (lineVal k g) := by
  rw [lineVal, affineRing_precomp]
  rfl

def linePoint {Z : Scheme.{u}} (f : Z ⟶ ground k)
    (x : Z.presheaf.obj (op ⊤)) : Z ⟶ line k :=
  affineHom (CommRingCat.ofHom (Polynomial.eval₂RingHom (affineRing f).hom x))

theorem linePoint_over {Z : Scheme.{u}} (f : Z ⟶ ground k)
    (x : Z.presheaf.obj (op ⊤)) : linePoint k f x ≫ lineMap k = f := by
  apply affineRing_injective
  rw [lineMap, affineRing_postcomp, linePoint, affineRing_affineHom]
  apply CommRingCat.hom_ext
  ext a
  exact Polynomial.eval₂_C _ _

theorem lineVal_linePoint {Z : Scheme.{u}} (f : Z ⟶ ground k)
    (x : Z.presheaf.obj (op ⊤)) : lineVal k (linePoint k f x) = x := by
  rw [lineVal, linePoint, affineRing_affineHom]
  exact Polynomial.eval₂_X _ _

theorem line_smooth : Smooth (lineMap k) := by
  rw [lineMap, HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap k (Polynomial k)).Smooth
  rw [RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩

abbrev coverPoly : (Polynomial k)[X] := Polynomial.X ^ 2 - Polynomial.C Polynomial.X
abbrev coverRing := AdjoinRoot (coverPoly k)
abbrev coverMap : Spec (CommRingCat.of (coverRing k)) ⟶ line k :=
  Spec.map (CommRingCat.ofHom (AdjoinRoot.of (coverPoly k)))
abbrev coverOver : Over (line k) := Over.mk (coverMap k)

theorem coverMonic : (coverPoly k).Monic := Polynomial.monic_X_pow_sub_C _ (by decide)

theorem cover_finite : IsFinite (coverMap k) := by
  rw [coverMap, IsFinite.SpecMap_iff]
  change (algebraMap (Polynomial k) (coverRing k)).Finite
  rw [RingHom.finite_algebraMap]
  exact (coverMonic k).finite_adjoinRoot

theorem cover_flat_surj : Flat (coverMap k) ∧ Surjective (coverMap k) := by
  have : Module.Free (Polynomial k) (coverRing k) := (coverMonic k).free_adjoinRoot
  have hinj : Function.Injective (AdjoinRoot.of (coverPoly k)) :=
    AdjoinRoot.of.injective_of_degree_ne_zero (by rw [coverPoly, Polynomial.degree_X_pow_sub_C (by decide : 0 < 2)]; decide)
  have : Nontrivial (coverRing k) := hinj.nontrivial
  rw [coverMap, flat_and_surjective_SpecMap_iff]
  change (algebraMap (Polynomial k) (coverRing k)).FaithfullyFlat
  rw [RingHom.faithfullyFlat_algebraMap_iff]
  infer_instance

theorem cover_lfp : LocallyOfFinitePresentation (coverMap k) := by
  rw [coverMap, LocallyOfFinitePresentation.SpecMap_iff]
  change (algebraMap (Polynomial k) (coverRing k)).FinitePresentation
  rw [RingHom.finitePresentation_algebraMap]
  infer_instance

theorem root_sq : AdjoinRoot.root (coverPoly k) ^ 2 =
    AdjoinRoot.of (coverPoly k) Polynomial.X := by
  have h := AdjoinRoot.aeval_eq (f := coverPoly k) (coverPoly k)
  rw [AdjoinRoot.mk_self] at h
  simpa [coverPoly, sub_eq_zero, AdjoinRoot.algebraMap_eq] using h

abbrev affineCoord (R : CommRingCat.{u}) (x : R) :
    (Spec R).presheaf.obj (op ⊤) := (Scheme.ΓSpecIso R).inv x

theorem affineCoord_apply {Z : Scheme.{u}} {R : CommRingCat.{u}} (f : Z ⟶ Spec R) (r : R) :
    f.appTop (affineCoord R r) = affineRing f r := rfl

structure RootChart {B : Scheme.{u}} (A : Over B) (a : B.presheaf.obj (op ⊤)) where
  coord : A.left.presheaf.obj (op ⊤)
  square : coord ^ 2 = A.hom.appTop a
  lift {Z : Over B} (x : Z.left.presheaf.obj (op ⊤)) (hx : x ^ 2 = Z.hom.appTop a) : Z ⟶ A
  lift_coord {Z : Over B} (x : Z.left.presheaf.obj (op ⊤)) (hx : x ^ 2 = Z.hom.appTop a) :
    (lift x hx).left.appTop coord = x
  ext_coord {Z : Over B} {f g : Z ⟶ A} (h : f.left.appTop coord = g.left.appTop coord) : f = g

namespace RootChart

variable {B : Scheme.{u}} {A : Over B} {a : B.presheaf.obj (op ⊤)}
    (R : RootChart A a)

def val {Z : Over B} (f : Z ⟶ A) : Z.left.presheaf.obj (op ⊤) :=
  f.left.appTop R.coord

theorem val_sq {Z : Over B} (f : Z ⟶ A) : R.val f ^ 2 = Z.hom.appTop a := by
  rw [val, ← map_pow, R.square, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Over.w]

theorem val_comp {W Z : Over B} (f : W ⟶ Z) (g : Z ⟶ A) :
    R.val (f ≫ g) = f.left.appTop (R.val g) :=
  congrArg (fun r : A.left.presheaf.obj (op ⊤) ⟶ W.left.presheaf.obj (op ⊤) => r R.coord)
    (Scheme.Hom.comp_appTop _ _)

theorem val_lift {Z : Over B} (x : Z.left.presheaf.obj (op ⊤)) (hx) :
    R.val (R.lift x hx) = x := R.lift_coord x hx

theorem val_injective {Z : Over B} : Function.Injective (R.val (Z := Z)) :=
  fun _ _ h => R.ext_coord h

def pull {D : Scheme.{u}} (f : D ⟶ B) :
    RootChart ((Over.pullback f).obj A) (f.appTop a) where
  coord := (pullback.fst A.hom f).appTop R.coord
  square := by
    rw [← map_pow, R.square, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      pullback.condition, Scheme.Hom.comp_appTop]
    rfl
  lift {Z} x hx := by
    let V := (Over.map f).obj Z
    have hh : x ^ 2 = V.hom.appTop a := by
      change x ^ 2 = (Z.hom ≫ f).appTop a
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      exact hx
    let m := R.lift (Z := V) x hh
    exact Over.homMk (pullback.lift m.left Z.hom (Over.w m)) (pullback.lift_snd _ _ _)
  lift_coord {Z} x hx := by
    have hh : x ^ 2 = ((Over.map f).obj Z).hom.appTop a := by
      change x ^ 2 = (Z.hom ≫ f).appTop a
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      exact hx
    let m : (Over.map f).obj Z ⟶ A := R.lift x hh
    change (pullback.lift m.left Z.hom (Over.w m)).appTop
      ((pullback.fst A.hom f).appTop R.coord) = x
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop]
    erw [pullback.lift_fst]
    exact R.lift_coord _ _
  ext_coord {Z} {g h} e := by
    let V := (Over.map f).obj Z
    let g' : V ⟶ A := Over.homMk (g.left ≫ pullback.fst A.hom f) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ f) (Over.w g))
    let h' : V ⟶ A := Over.homMk (h.left ≫ pullback.fst A.hom f) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ f) (Over.w h))
    have hh : g' = h' := R.ext_coord (by
      change (g.left ≫ pullback.fst A.hom f).appTop R.coord =
        (h.left ≫ pullback.fst A.hom f).appTop R.coord
      simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using e)
    exact Over.OverMorphism.ext (pullback.hom_ext (congrArg Over.Hom.left hh)
      ((Over.w g).trans (Over.w h).symm))

end RootChart

def coverChart : RootChart (coverOver k) (affineCoord _ (Polynomial.X : Polynomial k)) where
  coord := affineCoord _ (AdjoinRoot.root (coverPoly k))
  square := by
    change ((Scheme.ΓSpecIso (CommRingCat.of (coverRing k))).inv (AdjoinRoot.root (coverPoly k))) ^ 2 = _
    rw [← map_pow, root_sq]
    change (Scheme.ΓSpecIso _).inv _ = (Spec.map _).appTop ((Scheme.ΓSpecIso _).inv _)
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]
    rfl
  lift {Z} x hx := by
    have hr : (coverPoly k).eval₂ (affineRing Z.hom).hom x = 0 := by
      simpa [coverPoly, sub_eq_zero, affineCoord_apply] using hx
    refine Over.homMk (affineHom (CommRingCat.ofHom (AdjoinRoot.lift _ x hr))) ?_
    apply affineRing_injective
    change affineRing (_ ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.of (coverPoly k)))) = _
    rw [affineRing_postcomp, affineRing_affineHom]
    apply CommRingCat.hom_ext
    exact AdjoinRoot.lift_comp_of hr
  lift_coord {Z} x hx := by
    have hr : (coverPoly k).eval₂ (affineRing Z.hom).hom x = 0 := by
      simpa [coverPoly, sub_eq_zero, affineCoord_apply] using hx
    change (affineHom (CommRingCat.ofHom (AdjoinRoot.lift _ x hr))).appTop
      (affineCoord _ (AdjoinRoot.root (coverPoly k))) = x
    rw [affineCoord_apply, affineRing_affineHom]
    exact AdjoinRoot.lift_root hr
  ext_coord {Z} {f g} h := by
    apply Over.OverMorphism.ext
    apply affineRing_injective
    apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · have hfg : f.left ≫ coverMap k = g.left ≫ coverMap k := (Over.w f).trans (Over.w g).symm
      change f.left ≫ Spec.map _ = g.left ≫ Spec.map _ at hfg
      have hh := congrArg affineRing hfg
      simp only [affineRing_postcomp] at hh
      exact congrArg CommRingCat.Hom.hom hh
    · exact h

theorem two_zero {S : Scheme.{u}} (hS : (2 : S.presheaf.obj (op ⊤)) = 0)
    {Z : Scheme.{u}} (f : Z ⟶ S) : (2 : Z.presheaf.obj (op ⊤)) = 0 := by
  simpa only [map_ofNat, map_zero] using congrArg (fun x => f.appTop x) hS

theorem sq_add {R : Type u} [CommRing R] (h : (2 : R) = 0) (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by rw [add_sq, h, zero_mul, zero_mul, add_zero]

theorem sq_sub {R : Type u} [CommRing R] (h : (2 : R) = 0) (x y : R) :
    (x - y) ^ 2 = x ^ 2 + y ^ 2 := by rw [sub_eq_add_neg, sq_add h, neg_sq]

namespace RootChart

variable {S : Scheme.{u}} {A D : Over S} {d : S.presheaf.obj (op ⊤)}
    (R : RootChart A 0) (T : RootChart D d)

def add (hS : (2 : S.presheaf.obj (op ⊤)) = 0) : A ⊗ D ⟶ D :=
  T.lift (R.val (fst A D) + T.val (snd A D)) (by
    rw [sq_add (two_zero hS (A ⊗ D).hom), R.val_sq, T.val_sq, map_zero, zero_add])

theorem val_add (hS : (2 : S.presheaf.obj (op ⊤)) = 0)
    {Z : Over S} (f : Z ⟶ A ⊗ D) :
    T.val (f ≫ R.add T hS) = R.val (f ≫ fst A D) + T.val (f ≫ snd A D) := by
  rw [T.val_comp, add, T.val_lift, map_add, R.val_comp, T.val_comp]

def one : (𝟙_ (Over S)) ⟶ A := R.lift 0 (by simp)

theorem val_one_self : R.val R.one = 0 := R.val_lift _ _

theorem val_one {Z : Over S} (f : Z ⟶ 𝟙_ (Over S)) :
    R.val (f ≫ R.one) = 0 := by
  rw [R.val_comp, R.val_one_self, map_zero]

abbrev grpObj (hS : (2 : S.presheaf.obj (op ⊤)) = 0) : GrpObj A where
  one := R.one
  mul := R.add R hS
  one_mul := by
    apply R.val_injective
    simp only [val_add, whiskerRight_fst, whiskerRight_snd, val_one, zero_add, leftUnitor_hom]
  mul_one := by
    apply R.val_injective
    simp only [val_add, whiskerLeft_fst, whiskerLeft_snd, val_one, add_zero, rightUnitor_hom]
  mul_assoc := by
    apply R.val_injective
    rw [← Category.assoc (α_ A A A).hom]
    simp only [val_add, whiskerRight_fst, whiskerRight_snd]
    rw [Category.assoc (α_ A A A).hom _ (fst A A), whiskerLeft_fst, associator_hom_fst,
      Category.assoc (α_ A A A).hom _ (snd A A), whiskerLeft_snd,
      ← Category.assoc (α_ A A A).hom, val_add]
    simp only [Category.assoc, associator_hom_snd_fst, associator_hom_snd_snd, add_assoc]
  inv := 𝟙 A
  left_inv := by
    apply R.val_injective
    simp only [val_add, lift_fst, lift_snd, val_one, ← two_mul, two_zero hS A.hom, zero_mul]
  right_inv := by
    apply R.val_injective
    simp only [val_add, lift_fst, lift_snd, val_one, ← two_mul, two_zero hS A.hom, zero_mul]

def changeParam {a b : S.presheaf.obj (op ⊤)} (V : RootChart A a) (h : a = b) :
    RootChart A b := h ▸ V

theorem changeParam_val {a b : S.presheaf.obj (op ⊤)} (V : RootChart A a) (h : a = b)
    {Z : Over S} (f : Z ⟶ A) : (V.changeParam h).val f = V.val f := by
  subst b
  rfl

theorem pull_val_map {a : S.presheaf.obj (op ⊤)} (V : RootChart A a)
    {B : Scheme.{u}} (b : B ⟶ S) {Z : Over S} (f : Z ⟶ A) :
    (V.pull b).val ((Over.pullback b).map f) =
      (pullback.fst Z.hom b).appTop (V.val f) := by
  change (pullback.lift (pullback.fst Z.hom b ≫ f.left) _ _).appTop
      ((pullback.fst A.hom b).appTop V.coord) = _
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, pullback.lift_fst,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rfl

end RootChart

abbrev zeroPoint : ground k ⟶ line k := linePoint k (𝟙 _) 0
abbrev kernelOver : Over (ground k) := (Over.pullback (zeroPoint k)).obj (coverOver k)

def kernelChart : RootChart (kernelOver k) 0 :=
  ((coverChart k).pull (zeroPoint k)).changeParam (lineVal_linePoint k _ _)

theorem kernel_finite : IsFinite (kernelOver k).hom := by
  have := cover_finite k
  change IsFinite (pullback.snd (coverMap k) (zeroPoint k))
  infer_instance

theorem ground_two [CharP k 2] : (2 : (ground k).presheaf.obj (op ⊤)) = 0 := by
  have hh : (2 : k) = 0 := by exact_mod_cast (CharP.cast_eq_zero k 2)
  simpa only [map_ofNat, map_zero] using
    congrArg (fun x : k => (Scheme.ΓSpecIso (CommRingCat.of k)).inv x) hh

abbrev alpha [CharP k 2] : Grp (Over (ground k)) :=
  { X := kernelOver k, grp := (kernelChart k).grpObj (ground_two k) }

abbrev alphaBase [CharP k 2] {B : Scheme.{u}} (b : B ⟶ ground k) :=
  (baseGroup (alpha k) b).X

def alphaChart [CharP k 2] {B : Scheme.{u}} (b : B ⟶ ground k) :
    RootChart (alphaBase k b) 0 := by
  have hh : b.appTop (0 : (ground k).presheaf.obj (op ⊤)) = 0 := b.appTop.hom.map_zero
  exact ((kernelChart k).pull b).changeParam hh

theorem alpha_one [CharP k 2] {B : Scheme.{u}} (b : B ⟶ ground k) (Z : Over B)
    (f : Z ⟶ 𝟙_ (Over B)) :
    (alphaChart k b).val (f ≫ MonObj.one (X := alphaBase k b)) = 0 := by
  let F := Over.pullback b
  let R := kernelChart k
  change (alphaChart k b).val (f ≫ Functor.LaxMonoidal.ε F ≫ F.map R.one) = 0
  unfold alphaChart
  erw [← Category.assoc, RootChart.changeParam_val, RootChart.val_comp,
    RootChart.pull_val_map, RootChart.val_one_self, map_zero, map_zero]

theorem alpha_mul [CharP k 2] {B : Scheme.{u}} (b : B ⟶ ground k) {Z : Over B}
    (f : Z ⟶ alphaBase k b ⊗ alphaBase k b) :
    (alphaChart k b).val (f ≫ MonObj.mul (X := alphaBase k b)) =
      (alphaChart k b).val (f ≫ fst _ _) + (alphaChart k b).val (f ≫ snd _ _) := by
  let F := Over.pullback b
  let R := kernelChart k
  let A := kernelOver k
  change (alphaChart k b).val (f ≫ Functor.LaxMonoidal.μ F A A ≫ F.map (R.add R (ground_two k))) = _
  unfold alphaChart
  erw [← Category.assoc, RootChart.changeParam_val, RootChart.changeParam_val,
    RootChart.changeParam_val]
  change Z ⟶ F.obj A ⊗ F.obj A at f
  change (R.pull b).val ((f ≫ Functor.LaxMonoidal.μ F A A) ≫ F.map (R.add R _)) =
    (R.pull b).val (f ≫ fst (F.obj A) (F.obj A)) +
    (R.pull b).val (f ≫ snd (F.obj A) (F.obj A))
  rw [RootChart.val_comp _ (f ≫ Functor.LaxMonoidal.μ F A A), RootChart.pull_val_map]
  have h := R.val_add R (ground_two k) (𝟙 (A ⊗ A))
  rw [Category.id_comp, Category.id_comp, Category.id_comp] at h
  rw [h, map_add, map_add]
  have fork₁ : f ≫ fst (F.obj A) (F.obj A) = (f ≫ Functor.LaxMonoidal.μ F A A) ≫ F.map (fst A A) := by
    rw [Category.assoc, Functor.Monoidal.μ_fst]
  have fork₂ : f ≫ snd (F.obj A) (F.obj A) = (f ≫ Functor.LaxMonoidal.μ F A A) ≫ F.map (snd A A) := by
    rw [Category.assoc, Functor.Monoidal.μ_snd]
  rw [fork₁, fork₂]
  simp only [RootChart.val_comp _ (f ≫ Functor.LaxMonoidal.μ F A A)]
  erw [R.pull_val_map b (fst A A), R.pull_val_map b (snd A A)]

section

variable [CharP k 2] {B : Scheme.{u}} (b : B ⟶ ground k) {D : Over B}
    {d : B.presheaf.obj (op ⊤)} (T : RootChart D d)

abbrev rootMod : Mod (Over B) (alphaBase k b) where
  X := D
  mod := {
    smul := (alphaChart k b).add T (two_zero (ground_two k) b)
    one_smul := by
      change MonObj.one (X := alphaBase k b) ▷ D ≫ _ = (λ_ D).hom
      apply T.val_injective
      simp only [RootChart.val_add, whiskerRight_fst, whiskerRight_snd,
        alpha_one, zero_add, leftUnitor_hom]
    mul_smul := by
      change MonObj.mul (X := alphaBase k b) ▷ D ≫ _ =
        (α_ (alphaBase k b) (alphaBase k b) D).hom ≫ (alphaBase k b ◁ _) ≫ _
      apply T.val_injective
      rw [← Category.assoc (α_ (alphaBase k b) (alphaBase k b) D).hom]
      simp only [RootChart.val_add, whiskerRight_fst, whiskerRight_snd, alpha_mul]
      rw [Category.assoc (α_ (alphaBase k b) (alphaBase k b) D).hom _ (fst _ _),
        whiskerLeft_fst, associator_hom_fst,
        Category.assoc (α_ (alphaBase k b) (alphaBase k b) D).hom _ (snd _ _),
        whiskerLeft_snd, ← Category.assoc (α_ (alphaBase k b) (alphaBase k b) D).hom,
        RootChart.val_add]
      simp only [Category.assoc, associator_hom_snd_fst, associator_hom_snd_snd, add_assoc] }

theorem rootMod_transitive :
    letI := (rootMod k b T).mod
    IsIso (ModObj.leftSMul (alphaBase k b) D) := by
  let := (rootMod k b T).mod
  apply ModObj.isIso_leftSMul_iff.mpr
  intro Z x y
  let R := alphaChart k b
  have twoZ := two_zero (two_zero (ground_two k) b) Z.hom
  have hs : (T.val y - T.val x) ^ 2 = Z.hom.appTop 0 := by
    rw [sq_sub twoZ, T.val_sq, T.val_sq, ← two_mul, twoZ, zero_mul, map_zero]
  let m := R.lift (T.val y - T.val x) hs
  have action (v : Z ⟶ alphaBase k b) :
      T.val (v • x) = R.val v + T.val x := by
    change T.val (CartesianMonoidalCategory.lift v x ≫ R.add T _) = _
    rw [RootChart.val_add, lift_fst, lift_snd]
  refine ⟨m, T.val_injective ?_, ?_⟩
  · rw [action, RootChart.val_lift, sub_add_cancel]
  · intro v hv
    apply R.val_injective
    change R.val v = R.val (R.lift _ hs)
    rw [R.val_lift, eq_sub_iff_add_eq, ← action, hv]

abbrev rootTorsor (q : B ⟶ line k) : Torsor (baseGroup (alpha k) b) where
  obj := rootMod k b ((coverChart k).pull q)
  flat := by
    have := (cover_flat_surj k).1
    change Flat (pullback.snd (coverMap k) q)
    infer_instance
  surjective := by
    have := (cover_flat_surj k).2
    change Surjective (pullback.snd (coverMap k) q)
    infer_instance
  locallyOfFinitePresentation := by
    have := cover_lfp k
    change LocallyOfFinitePresentation (pullback.snd (coverMap k) q)
    infer_instance
  simplyTransitive := rootMod_transitive k b ((coverChart k).pull q)

end

abbrev squareBase := pullback (lineMap k) (lineMap k)
abbrev xProj : squareBase k ⟶ line k := pullback.fst (lineMap k) (lineMap k)
abbrev yProj : squareBase k ⟶ line k := pullback.snd (lineMap k) (lineMap k)
abbrev squareMap : squareBase k ⟶ ground k := yProj k ≫ lineMap k

def productPoint : squareBase k ⟶ line k :=
  linePoint k (squareMap k) (lineVal k (xProj k) * lineVal k (yProj k))

def rational (a : (ground k).presheaf.obj (op ⊤)) :
    Over.mk (𝟙 (ground k)) ⟶ lineOver k :=
  Over.homMk (linePoint k (𝟙 _) a) (linePoint_over k _ _)

abbrev slice (a : (ground k).presheaf.obj (op ⊤)) : line k ⟶ squareBase k :=
  fiberInclusion (lineOver k) (lineOver k) (rational k a)

theorem slice_val (a : (ground k).presheaf.obj (op ⊤)) :
    (slice k a).appTop ((productPoint k).appTop (affineCoord _ (Polynomial.X : Polynomial k))) =
      (lineMap k).appTop a * affineCoord _ (Polynomial.X : Polynomial k) := by
  change (slice k a).appTop (lineVal k (productPoint k)) = _
  rw [productPoint, lineVal_linePoint, map_mul, ← lineVal_precomp, ← lineVal_precomp]
  have hx : slice k a ≫ xProj k = lineMap k ≫ linePoint k (𝟙 _) a :=
    pullback.lift_fst _ _ _
  have hy : slice k a ≫ yProj k = 𝟙 _ := pullback.lift_snd _ _ _
  rw [hx, hy, lineVal_precomp, lineVal_linePoint]
  change _ * Scheme.Hom.appTop (𝟙 (line k)) _ = _
  rw [Scheme.Hom.id_appTop]
  rfl

theorem coordinate_not_square (x : (line k).presheaf.obj (op ⊤)) :
    x ^ 2 ≠ affineCoord _ (Polynomial.X : Polynomial k) := by
  intro h
  let e := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).hom
  have he : e (x ^ 2) = e (affineCoord _ (Polynomial.X : Polynomial k)) :=
    congrArg (fun z => e z) h
  have inv_hom : e (affineCoord _ (Polynomial.X : Polynomial k)) = Polynomial.X := by
    exact DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv_hom_id) _
  rw [map_pow, inv_hom] at he
  have hn := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X] at hn
  omega

theorem line_connected : ConnectedSpace (line k) := by
  change ConnectedSpace (PrimeSpectrum (Polynomial k))
  exact @IrreducibleSpace.connectedSpace _ _ (PrimeSpectrum.irreducibleSpace (R := Polynomial k))

theorem impossible : ¬ (type_of% @OMA.S_mo_86041.main) := by
  intro h
  let K := AlgebraicClosure (ULift (ZMod 2))
  have : CharP K 2 := inferInstance
  have hc := line_connected K
  obtain ⟨e, _, _⟩ :=
    h K (lineOver K) (lineOver K) (line_smooth K) (line_smooth K) hc hc (alpha K)
      (kernel_finite K) (rational K 0) (rational K 1)
  let P := rootTorsor K (squareMap K) (productPoint K)
  let T := (coverChart K).pull (productPoint K)
  let I := T.pull (slice K 0)
  let J := T.pull (slice K 1)
  let s : Over.mk (𝟙 (line K)) ⟶ (Over.pullback (slice K 0)).obj P.obj.X :=
    I.lift 0 (by
      change (0 : (line K).presheaf.obj (op ⊤)) ^ 2 =
        Scheme.Hom.appTop (𝟙 (line K)) ((slice K 0).appTop
          ((productPoint K).appTop (affineCoord _ (Polynomial.X : Polynomial K))))
      rw [slice_val, map_zero, zero_mul, map_zero, zero_pow (by decide : 2 ≠ 0)])
  have he : (Over.pullback (slice K 0)).obj P.obj.X ≅
      (Over.pullback (slice K 1)).obj P.obj.X := e P
  let w := s ≫ he.hom
  have hw := J.val_sq w
  change J.val w ^ 2 = Scheme.Hom.appTop (𝟙 (line K)) ((slice K 1).appTop
    ((productPoint K).appTop (affineCoord _ (Polynomial.X : Polynomial K)))) at hw
  apply coordinate_not_square K (J.val w)
  refine hw.trans ?_
  rw [slice_val, map_one, one_mul, Scheme.Hom.id_appTop]
  rfl

end

end OMA.Aux_mo_86041

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86041.main) := by
  exact OMA.Aux_mo_86041.impossible
