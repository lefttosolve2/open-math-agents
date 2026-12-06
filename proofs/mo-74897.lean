import OMAStatements.S_mo_74897

namespace OMA.S_mo_74897

open CategoryTheory MonoidalCategory

namespace PresentedHom

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]

@[simp]
theorem interpret_diagram (A : FrobeniusObject C) {X Y : Wire} (f : Diagram X Y) :
    interpret A (diagram f) = Diagram.eval A f := rfl

theorem eq_of_interpret {X Y : Wire} {f g : PresentedHom X Y}
    (h : ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
      (A : FrobeniusObject C), interpret A f = interpret A g) : f = g := by
  rcases f with ⟨f⟩
  rcases g with ⟨g⟩
  exact Quotient.sound h

def identity (X : Wire) : PresentedHom X X := diagram (Diagram.id X)

def compose {X Y Z : Wire} : PresentedHom X Y → PresentedHom Y Z → PresentedHom X Z :=
  Quotient.map₂ Diagram.comp (fun _ _ hf _ _ hg C _ _ _ A => by
    change Diagram.eval A _ ≫ Diagram.eval A _ = Diagram.eval A _ ≫ Diagram.eval A _
    rw [hf C A, hg C A])

def tensor {W X Y Z : Wire} :
    PresentedHom W X → PresentedHom Y Z → PresentedHom (.tensor W Y) (.tensor X Z) :=
  Quotient.map₂ Diagram.tensor (fun _ _ hf _ _ hg C _ _ _ A => by
    change Diagram.eval A _ ⊗ₘ Diagram.eval A _ = Diagram.eval A _ ⊗ₘ Diagram.eval A _
    rw [hf C A, hg C A])

@[simp]
theorem interpret_identity (A : FrobeniusObject C) (X : Wire) :
    interpret A (identity X) = 𝟙 _ := rfl

@[simp]
theorem interpret_compose (A : FrobeniusObject C) {X Y Z : Wire}
    (f : PresentedHom X Y) (g : PresentedHom Y Z) :
    interpret A (compose f g) = interpret A f ≫ interpret A g := by
  rcases f with ⟨f⟩
  rcases g with ⟨g⟩
  rfl

@[simp]
theorem interpret_tensor (A : FrobeniusObject C) {W X Y Z : Wire}
    (f : PresentedHom W X) (g : PresentedHom Y Z) :
    interpret A (tensor f g) = interpret A f ⊗ₘ interpret A g := by
  rcases f with ⟨f⟩
  rcases g with ⟨g⟩
  rfl

end PresentedHom

open PresentedHom in
instance wireCategory : Category Wire where
  Hom := PresentedHom
  id := identity
  comp := compose
  id_comp := by intros; apply eq_of_interpret; intros; simp
  comp_id := by intros; apply eq_of_interpret; intros; simp
  assoc := by intros; apply eq_of_interpret; intros; simp

namespace PresentedHom

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]

@[simp]
theorem interpret_id (A : FrobeniusObject C) (X : Wire) :
    interpret A (𝟙 X) = 𝟙 (Diagram.evalWire A X) := rfl

@[simp]
theorem interpret_comp (A : FrobeniusObject C) {X Y Z : Wire}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    interpret A (f ≫ g) = interpret A f ≫ interpret A g :=
  interpret_compose A f g

end PresentedHom

namespace PresentedHom

private def diagramIso {X Y : Wire} (f : Diagram X Y) (g : Diagram Y X)
    (h : ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
      (A : FrobeniusObject C), Diagram.eval A f ≫ Diagram.eval A g = 𝟙 _)
    (k : ∀ (C : Type 1) [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
      (A : FrobeniusObject C), Diagram.eval A g ≫ Diagram.eval A f = 𝟙 _) : X ≅ Y where
  hom := diagram f
  inv := diagram g
  hom_inv_id := eq_of_interpret h
  inv_hom_id := eq_of_interpret k

def associator (X Y Z : Wire) : Wire.tensor (X.tensor Y) Z ≅ X.tensor (Y.tensor Z) :=
  diagramIso (.assoc X Y Z) (.assocInv X Y Z)
    (by intros; simp [Diagram.eval]) (by intros; simp [Diagram.eval])

def leftUnitor (X : Wire) : Wire.tensor .empty X ≅ X :=
  diagramIso (.left X) (.leftInv X)
    (by intros; simp [Diagram.eval]) (by intros; simp [Diagram.eval])

def rightUnitor (X : Wire) : Wire.tensor X .empty ≅ X :=
  diagramIso (.right X) (.rightInv X)
    (by intros; simp [Diagram.eval]) (by intros; simp [Diagram.eval])

def braiding (X Y : Wire) : X.tensor Y ≅ Y.tensor X :=
  diagramIso (.braid X Y) (.braid Y X)
    (by intros; simp [Diagram.eval]) (by intros; simp [Diagram.eval])

end PresentedHom

open PresentedHom in
instance wireMonoidal : MonoidalCategory Wire where
  tensorUnit := .empty
  tensorObj := Wire.tensor
  tensorHom := tensor
  whiskerLeft X _ _ f := tensor (identity X) f
  whiskerRight f Y := tensor f (identity Y)
  associator := PresentedHom.associator
  leftUnitor := PresentedHom.leftUnitor
  rightUnitor := PresentedHom.rightUnitor
  tensorHom_def := by
    intros; apply eq_of_interpret; intros
    simpa using MonoidalCategory.tensorHom_def _ _
  id_tensorHom_id := by intros; apply eq_of_interpret; intros; simp
  tensorHom_comp_tensorHom := by intros; apply eq_of_interpret; intros; simp
  whiskerLeft_id := by intros; apply eq_of_interpret; intros; simp
  id_whiskerRight := by intros; apply eq_of_interpret; intros; simp
  associator_naturality := by
    intros; apply eq_of_interpret; intros
    simp [PresentedHom.associator, diagramIso, Diagram.eval]
  leftUnitor_naturality := by
    intros; apply eq_of_interpret; intros
    simp [PresentedHom.leftUnitor, diagramIso, Diagram.eval]
  rightUnitor_naturality := by
    intros; apply eq_of_interpret; intros
    simp [PresentedHom.rightUnitor, diagramIso, Diagram.eval]
  pentagon := by
    intros; apply eq_of_interpret; intros
    simp [PresentedHom.associator, diagramIso, Diagram.eval]
  triangle := by
    intros; apply eq_of_interpret; intros
    simp [PresentedHom.associator, PresentedHom.leftUnitor, PresentedHom.rightUnitor,
      diagramIso, Diagram.eval]

namespace PresentedHom

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]

@[simp]
theorem interpret_whiskerLeft (A : FrobeniusObject C) (X : Wire) {Y Z : Wire} (f : Y ⟶ Z) :
    interpret A (X ◁ f) = Diagram.evalWire A X ◁ interpret A f := by
  change interpret A (tensor (identity X) f) = _
  simp

@[simp]
theorem interpret_whiskerRight (A : FrobeniusObject C) {X Y : Wire} (f : X ⟶ Y) (Z : Wire) :
    interpret A (f ▷ Z) = interpret A f ▷ Diagram.evalWire A Z := by
  change interpret A (tensor f (identity Z)) = _
  simp

@[simp]
theorem interpret_associator (A : FrobeniusObject C) (X Y Z : Wire) :
    interpret A (α_ X Y Z).hom =
      (α_ (Diagram.evalWire A X) (Diagram.evalWire A Y) (Diagram.evalWire A Z)).hom := rfl

@[simp]
theorem interpret_associator_inv (A : FrobeniusObject C) (X Y Z : Wire) :
    interpret A (α_ X Y Z).inv =
      (α_ (Diagram.evalWire A X) (Diagram.evalWire A Y) (Diagram.evalWire A Z)).inv := rfl

end PresentedHom

namespace Diagram

@[simp]
theorem evalWire_tensorObj {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (A : FrobeniusObject C) (X Y : Wire) :
    evalWire A (X ⊗ Y) = evalWire A X ⊗ evalWire A Y := rfl

@[simp]
theorem evalWire_tensorUnit {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] (A : FrobeniusObject C) :
    evalWire A (𝟙_ Wire) = 𝟙_ C := rfl

end Diagram

open PresentedHom in
instance wireSymmetric : SymmetricCategory Wire where
  braiding := PresentedHom.braiding
  braiding_naturality_right := by
    intro X Y Z f
    apply eq_of_interpret
    intro C _ _ _ A
    simp only [interpret_comp, interpret_whiskerLeft, interpret_whiskerRight,
      interpret_diagram,
      PresentedHom.braiding, diagramIso, Diagram.eval, Diagram.evalWire_tensorObj]
    exact BraidedCategory.braiding_naturality_right (Diagram.evalWire A X) (interpret A f)
  braiding_naturality_left := by
    intro X Y f Z
    apply eq_of_interpret
    intro C _ _ _ A
    simp only [interpret_comp, interpret_whiskerLeft, interpret_whiskerRight,
      interpret_diagram,
      PresentedHom.braiding, diagramIso, Diagram.eval, Diagram.evalWire_tensorObj]
    exact BraidedCategory.braiding_naturality_left (interpret A f) (Diagram.evalWire A Z)
  hexagon_forward := by
    intro X Y Z
    apply eq_of_interpret
    intro C _ _ _ A
    simp only [interpret_comp, interpret_whiskerLeft, interpret_whiskerRight,
      interpret_associator, interpret_diagram,
      PresentedHom.braiding, diagramIso, Diagram.eval, Diagram.evalWire_tensorObj]
    exact BraidedCategory.hexagon_forward
      (Diagram.evalWire A X) (Diagram.evalWire A Y) (Diagram.evalWire A Z)
  hexagon_reverse := by
    intro X Y Z
    apply eq_of_interpret
    intro C _ _ _ A
    simp only [interpret_comp, interpret_whiskerLeft, interpret_whiskerRight,
      interpret_associator_inv, interpret_diagram,
      PresentedHom.braiding, diagramIso, Diagram.eval, Diagram.evalWire_tensorObj]
    exact BraidedCategory.hexagon_reverse
      (Diagram.evalWire A X) (Diagram.evalWire A Y) (Diagram.evalWire A Z)
  symmetry := by
    intro X Y
    apply eq_of_interpret
    intro C _ _ _ A
    simp only [interpret_comp,
      interpret_id, interpret_diagram,
      PresentedHom.braiding, diagramIso, Diagram.eval, Diagram.evalWire_tensorObj]
    exact SymmetricCategory.symmetry (Diagram.evalWire A X) (Diagram.evalWire A Y)

/-- The circle and the four Frobenius generators in the presented category. -/
def generatingObject : FrobeniusObject Wire where
  X := .circle
  mul := diagram .merge
  unit := diagram .create
  comul := diagram .split
  counit := diagram .cap
  mul_assoc := PresentedHom.eq_of_interpret (fun _ _ _ _ A => A.mul_assoc)
  unit_mul := PresentedHom.eq_of_interpret (fun _ _ _ _ A => A.unit_mul)
  mul_unit := PresentedHom.eq_of_interpret (fun _ _ _ _ A => A.mul_unit)
  mul_comm := PresentedHom.eq_of_interpret (fun _ _ _ _ A => A.mul_comm)
  comul_assoc := PresentedHom.eq_of_interpret (fun _ _ _ _ A => A.comul_assoc)
  counit_comul := PresentedHom.eq_of_interpret (fun _ _ _ _ A => A.counit_comul)
  comul_counit := PresentedHom.eq_of_interpret (fun _ _ _ _ A => A.comul_counit)
  comul_comm := PresentedHom.eq_of_interpret (fun _ _ _ _ A => A.comul_comm)
  frobenius_left := PresentedHom.eq_of_interpret (fun _ _ _ _ A => A.frobenius_left)
  frobenius_right := PresentedHom.eq_of_interpret (fun _ _ _ _ A => A.frobenius_right)


namespace Diagram

/-- Canonical interpretation as a functor on the presented category. -/
def realization {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]
    (A : FrobeniusObject C) : Wire ⥤ C where
  obj := evalWire A
  map := PresentedHom.interpret A
  map_id := PresentedHom.interpret_identity A
  map_comp := PresentedHom.interpret_compose A

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [SymmetricCategory C]

instance realizationMonoidal (A : FrobeniusObject C) : (realization A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := by intros; simp [realization, Category.id_comp, Category.comp_id]
      μIso_hom_natural_right := by intros; simp [realization, Category.id_comp, Category.comp_id]
      associativity := by intros; simp [realization, Category.id_comp, Category.comp_id]
      left_unitality := by
        intro X
        simp [realization, Category.id_comp]
        change (λ_ (evalWire A X)).hom = 𝟙 _ ≫ (λ_ (evalWire A X)).hom
        exact (Category.id_comp _).symm
      right_unitality := by
        intro X
        simp [realization, Category.id_comp]
        change (ρ_ (evalWire A X)).hom = 𝟙 _ ≫ (ρ_ (evalWire A X)).hom
        exact (Category.id_comp _).symm }


instance realizationBraided (A : FrobeniusObject C) : (realization A).Braided where
  braided X Y := by
    change 𝟙 _ ≫ PresentedHom.interpret A (β_ X Y).hom =
      (β_ (evalWire A X) (evalWire A Y)).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    rfl

/-- The canonical interpretation maps the generating object and its structure maps
to the specified Frobenius object and its four generators. -/
theorem realization_generators (A : FrobeniusObject C) :
    (realization A).obj generatingObject.X = A.X ∧
    (realization A).map generatingObject.mul = A.mul ∧
    (realization A).map generatingObject.unit = A.unit ∧
    (realization A).map generatingObject.comul = A.comul ∧
    (realization A).map generatingObject.counit = A.counit :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end Diagram


/-- An integer-valued symmetric monoidal interpretation used to separate the
two closed diagrams. Tensor and composition both add the exponents. -/
private inductive ExponentModel : Type 1
  | unit

private instance exponentCategory : Category.{0} ExponentModel where
  Hom _ _ := ℤ
  id _ := 0
  comp f g := f + g
  id_comp := zero_add
  comp_id := add_zero
  assoc := add_assoc

private abbrev exponent {X Y : ExponentModel} (f : X ⟶ Y) : ℤ := f

private def exponentIso (X Y : ExponentModel) : X ≅ Y := ⟨(0 : ℤ), (0 : ℤ), rfl, rfl⟩

private instance exponentMonoidal : MonoidalCategory ExponentModel where
  tensorUnit := .unit
  tensorObj _ _ := .unit
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := exponent f + exponent g
  associator _ _ _ := exponentIso _ _
  leftUnitor _ := exponentIso _ _
  rightUnitor _ := exponentIso _ _
  tensorHom_def := by intros; rfl
  id_tensorHom_id := by intros; rfl
  tensorHom_comp_tensorHom := by
    intro _ _ _ _ _ _ f g h k
    change (exponent f + exponent g) + (exponent h + exponent k) =
      (exponent f + exponent h) + (exponent g + exponent k)
    ac_rfl
  whiskerLeft_id := by intros; rfl
  id_whiskerRight := by intros; rfl
  associator_naturality := by
    intro _ _ _ _ _ _ f g h
    change (exponent f + exponent g + exponent h) + 0 = 0 + (exponent f + (exponent g + exponent h))
    simp [add_assoc]
  leftUnitor_naturality := by
    intro _ _ f
    change exponent f + 0 = 0 + exponent f
    simp
  rightUnitor_naturality := by
    intro _ _ f
    change exponent f + 0 = 0 + exponent f
    simp
  pentagon := by intros; rfl
  triangle := by intros; rfl

private instance exponentSymmetric : SymmetricCategory ExponentModel where
  braiding _ _ := exponentIso _ _
  braiding_naturality_right := by
    intro _ _ _ f
    change exponent f + 0 = 0 + exponent f
    simp
  braiding_naturality_left := by
    intro _ _ f _
    change exponent f + 0 = 0 + exponent f
    simp
  hexagon_forward := by intros; rfl
  hexagon_reverse := by intros; rfl
  symmetry := by intros; rfl

private def separatingObject : FrobeniusObject ExponentModel where
  X := .unit
  mul := (0 : ℤ)
  unit := (0 : ℤ)
  comul := (-1 : ℤ)
  counit := (1 : ℤ)
  mul_assoc := rfl
  unit_mul := rfl
  mul_unit := rfl
  mul_comm := rfl
  comul_assoc := rfl
  counit_comul := rfl
  comul_counit := rfl
  comul_comm := rfl
  frobenius_left := rfl
  frobenius_right := rfl

private theorem distinct :
    (diagram Diagram.sphere : Wire.empty ⟶ Wire.empty) ≠ diagram Diagram.twoSpheres := by
  intro h
  have h' := congrArg (PresentedHom.interpret separatingObject) h
  change (1 : ℤ) = 2 at h'
  exact (by decide : (1 : ℤ) ≠ 2) h'

private abbrev K := ZMod 2

private theorem square_scalar (g : (𝟙_ (ModuleCat K)) ⟶ (𝟙_ (ModuleCat K))) : g ≫ g = g := by
  change (ModuleCat.of K K ⟶ ModuleCat.of K K) at g
  have h (x : K) : g x = x * g 1 := by
    simpa only [smul_eq_mul, mul_one] using g.hom.map_smul x (1 : K)
  have hh (x : K) : x * x = x := by
    decide +revert
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change g (g x) = g x
  rw [h (g x), h x, mul_assoc, hh]

private theorem all_agree (F : Wire ⥤ ModuleCat K) [F.Monoidal] :
    F.map (diagram Diagram.sphere) = F.map (diagram Diagram.twoSpheres) := by
  let a := F.map (diagram Diagram.sphere)
  let i := Functor.Monoidal.εIso F
  let g : (𝟙_ (ModuleCat K)) ⟶ (𝟙_ (ModuleCat K)) := i.hom ≫ a ≫ i.inv
  have hg := square_scalar g
  have ha : a ≫ a = a := by
    apply (cancel_epi i.hom).mp
    apply (cancel_mono i.inv).mp
    simpa [g, Category.assoc] using hg
  change a = F.map (diagram Diagram.sphere ≫ diagram Diagram.sphere)
  rw [F.map_comp]
  exact ha.symm

private theorem finite_agree (F : Wire ⥤ FGModuleCat K) [F.Monoidal] :
    F.map (diagram Diagram.sphere) = F.map (diagram Diagram.twoSpheres) :=
  (ModuleCat.isFG K).ι.map_injective (all_agree (F ⋙ (ModuleCat.isFG K).ι))

private def unitFrobenius : FrobeniusObject (FGModuleCat K) where
  X := 𝟙_ (FGModuleCat K)
  mul := (λ_ _).hom
  unit := 𝟙 _
  comul := (λ_ _).inv
  counit := 𝟙 _
  mul_assoc := by monoidal
  unit_mul := by monoidal
  mul_unit := by monoidal
  mul_comm := by rw [braiding_tensorUnit_left]; monoidal
  comul_assoc := by monoidal
  counit_comul := by monoidal
  comul_counit := by monoidal
  comul_comm := by rw [braiding_tensorUnit_left]; monoidal
  frobenius_left := by monoidal
  frobenius_right := by monoidal

theorem result : type_of% @main :=
  ⟨distinct, fun A => finite_agree (Diagram.realization A), ⟨unitFrobenius⟩⟩

end OMA.S_mo_74897

theorem OMA.solution : type_of% @OMA.S_mo_74897.main := OMA.S_mo_74897.result
