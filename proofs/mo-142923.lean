import OMAStatements.S_mo_142923
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_142923

/-- If every morphism killed by `f` is zero and `f` is not mono, then `factorThruCoimage f`
is not mono. -/
theorem not_mono_k {C : Type*} [Category C] [HasZeroMorphisms C] {X Y : C} (f : X ⟶ Y)
    [HasKernel f] [HasCokernel (kernel.ι f)]
    (htriv : ∀ {W : C} (g : W ⟶ X), g ≫ f = 0 → g = 0) (hnm : ¬ Mono f)
    [Mono (Abelian.factorThruCoimage f)] : False := by
  have h0 : kernel.ι f ≫ 𝟙 X = 0 := by
    rw [Category.comp_id]
    exact htriv _ (kernel.condition f)
  letI : Mono (Abelian.coimage.π f) :=
    mono_of_mono_fac (cokernel.π_desc (f := kernel.ι f) (𝟙 X) h0)
  apply hnm
  rw [← Abelian.coimage.fac f]
  infer_instance

/-- Pointed types: types under the one-point type. -/
abbrev PtTy : Type 1 := Under (PUnit.{1} : Type)

instance : WellPowered.{0} PtTy :=
  inferInstanceAs (WellPowered.{0} (StructuredArrow (PUnit.{1} : Type) (𝟭 Type)))

instance : HasColimits PtTy :=
  inferInstanceAs (HasColimitsOfSize.{0, 0} (Under (PUnit.{1} : Type)))

/-- The constant morphism onto the base point. -/
def zeroHom (X Y : PtTy) : X ⟶ Y :=
  Under.homMk (TypeCat.ofHom (fun _ => Y.hom PUnit.unit))
    (ConcreteCategory.hom_ext _ _ (fun p => by cases p; rfl))

instance zm : HasZeroMorphisms PtTy where
  zero X Y := ⟨zeroHom X Y⟩
  comp_zero _ _ := Under.UnderMorphism.ext (ConcreteCategory.hom_ext _ _ (fun _ => rfl))
  zero_comp _ _ _ f := Under.UnderMorphism.ext (ConcreteCategory.hom_ext _ _ (fun _ =>
    ConcreteCategory.congr_hom (Under.w f) PUnit.unit))

/-- The one-point pointed type. -/
def Z0 : PtTy := Under.mk (𝟙 (PUnit.{1} : Type))

theorem isZero_Z0 : IsZero Z0 where
  unique_to Y := ⟨{ default := zeroHom Z0 Y
                    uniq := fun g => Under.UnderMorphism.ext (ConcreteCategory.hom_ext _ _
                      (fun x => by
                        cases x
                        exact ConcreteCategory.congr_hom (Under.w g) PUnit.unit)) }⟩
  unique_from Y := ⟨{ default := Under.homMk (TypeCat.ofHom (fun _ => PUnit.unit))
                        (ConcreteCategory.hom_ext _ _ (fun p => by cases p; rfl))
                      uniq := fun g => Under.UnderMorphism.ext (ConcreteCategory.hom_ext _ _
                        (fun x => PUnit.ext _ _)) }⟩

instance : HasZeroObject PtTy := ⟨⟨Z0, isZero_Z0⟩⟩

/-- `{*, a, b}` with base point `none`. -/
def A : PtTy := Under.mk (TypeCat.ofHom (fun _ : PUnit.{1} => (none : Option Bool)))

/-- `{*, c}` with base point `none`. -/
def B : PtTy := Under.mk (TypeCat.ofHom (fun _ : PUnit.{1} => (none : Option Unit)))

/-- `a, b ↦ c`. -/
def fAB : A ⟶ B :=
  Under.homMk (TypeCat.ofHom (Option.map (fun _ => ()) : Option Bool → Option Unit))
    (ConcreteCategory.hom_ext _ _ (fun _ => rfl))

theorem triv {W : PtTy} (g : W ⟶ A) (hg : g ≫ fAB = 0) : g = 0 := by
  refine Under.UnderMorphism.ext (ConcreteCategory.hom_ext _ _ fun x => ?_)
  have h := ConcreteCategory.congr_hom (congrArg CommaMorphism.right hg) x
  change Option.map (fun (_ : Bool) => ()) (g.right x) = none at h
  exact Option.map_eq_none_iff.mp h

/-- The maps `c ↦ a` and `c ↦ b`. -/
def u1 (t : Bool) : B ⟶ A :=
  Under.homMk (TypeCat.ofHom (Option.map (fun _ => t) : Option Unit → Option Bool))
    (ConcreteCategory.hom_ext _ _ (fun _ => rfl))

theorem not_mono : ¬ Mono fAB := by
  intro hm
  have h : u1 true ≫ fAB = u1 false ≫ fAB := by
    apply Under.UnderMorphism.ext
    apply ConcreteCategory.hom_ext
    intro x
    change Option.map (fun (_ : Bool) => ()) (Option.map (fun (_ : Unit) => true) x) =
      Option.map (fun (_ : Bool) => ()) (Option.map (fun (_ : Unit) => false) x)
    cases x <;> rfl
  have h2 := ConcreteCategory.congr_hom (congrArg CommaMorphism.right ((cancel_mono fAB).1 h))
    (some () : Option Unit)
  change (some true : Option Bool) = some false at h2
  simp at h2

end OMA.P_mo_142923

open OMA.P_mo_142923 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_142923.main) := by
  intro h
  letI := h PtTy fAB
  exact not_mono_k fAB triv not_mono
