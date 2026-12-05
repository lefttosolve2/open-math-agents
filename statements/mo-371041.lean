import Mathlib

open CategoryTheory Opposite Limits Bicategory

namespace OMA.S_mo_371041

structure Test where
  carrier : Type
  flip : carrier → carrier
  involutive : Function.Involutive flip
  admissible : (∀ x, flip x ≠ x) ∨ Subsingleton carrier

instance : CoeSort Test Type := ⟨Test.carrier⟩

structure Equivariant (X Y : Test) where
  toFun : X → Y
  equivariant : ∀ x, toFun (X.flip x) = Y.flip (toFun x)

instance {X Y : Test} : CoeFun (Equivariant X Y) (fun _ => X → Y) :=
  ⟨Equivariant.toFun⟩

instance : Category Test where
  Hom := Equivariant
  id _ := ⟨id, fun _ => rfl⟩
  comp f g := ⟨g ∘ f, fun x => by simp only [Function.comp_apply, f.equivariant, g.equivariant]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

instance {X Y : Test} : CoeFun (X ⟶ Y) (fun _ => X → Y) :=
  ⟨Equivariant.toFun⟩

def terminalTest : Test where
  carrier := PUnit
  flip := id
  involutive := fun _ => rfl
  admissible := Or.inr inferInstance

def orbitTest : Test where
  carrier := Bool
  flip := Bool.not
  involutive := by intro b; cases b <;> rfl
  admissible := Or.inl (by intro b; cases b <;> decide)

def orbitAt (T : Test) (t : T) : orbitTest ⟶ T :=
  ⟨fun b : Bool => cond b (T.flip t) t, by
    intro b
    cases b
    · rfl
    · exact (T.involutive t).symm⟩

def terminalMap (T : Test) : T ⟶ terminalTest :=
  ⟨fun _ => PUnit.unit, fun _ => rfl⟩

def fiberProduct {X Y Z : Test} (f : X ⟶ Z) (g : Y ⟶ Z) : Test where
  carrier := {a : X × Y // f a.1 = g a.2}
  flip a := ⟨⟨X.flip a.1.1, Y.flip a.1.2⟩, by
    change (f : Equivariant X Z) (X.flip a.1.1) = (g : Equivariant Y Z) (Y.flip a.1.2)
    rw [(f : Equivariant X Z).equivariant, (g : Equivariant Y Z).equivariant, a.2]⟩
  involutive a := Subtype.ext (Prod.ext (X.involutive _) (Y.involutive _))
  admissible := by
    rcases X.admissible with hx | hx
    · exact Or.inl fun a e => hx a.1.1 (congrArg (fun b : {a : X × Y // f a.1 = g a.2} => b.1.1) e)
    rcases Y.admissible with hy | hy
    · exact Or.inl fun a e => hy a.1.2 (congrArg (fun b : {a : X × Y // f a.1 = g a.2} => b.1.2) e)
    exact Or.inr inferInstance

def fiberFst {X Y Z : Test} (f : X ⟶ Z) (g : Y ⟶ Z) : fiberProduct f g ⟶ X :=
  ⟨fun a => a.1.1, fun _ => rfl⟩

def fiberSnd {X Y Z : Test} (f : X ⟶ Z) (g : Y ⟶ Z) : fiberProduct f g ⟶ Y :=
  ⟨fun a => a.1.2, fun _ => rfl⟩

def topology : GrothendieckTopology Test where
  sieves T := {S | ∃ (V : Test) (f : V ⟶ T), S f ∧ Function.Surjective f}
  top_mem' T := ⟨T, 𝟙 T, trivial, fun t => ⟨t, rfl⟩⟩
  pullback_stable' := by
    intro X Y S g h
    obtain ⟨V, f, hf, hsur⟩ := h
    refine ⟨fiberProduct g f, fiberFst g f, ?_, ?_⟩
    · have hcomm : fiberFst g f ≫ g = fiberSnd g f ≫ f := by
        change Equivariant.mk _ _ = Equivariant.mk _ _
        congr 1
        exact funext (fun a : fiberProduct g f => a.2)
      change S (fiberFst g f ≫ g)
      rw [hcomm]
      exact S.downward_closed hf _
    · intro y
      obtain ⟨v, hv⟩ := hsur (g y)
      exact ⟨⟨⟨y,v⟩, hv.symm⟩, rfl⟩
  transitive' := by
    intro X S hS R hR
    obtain ⟨V, f, hf, hsur⟩ := hS
    obtain ⟨W, g, hg, hsur'⟩ := hR hf
    exact ⟨W, g ≫ f, hg, hsur.comp hsur'⟩

abbrev Coeff := ZMod 3

def invariantFunctions (X : Test) : AddSubgroup (X → Coeff) where
  carrier := {f | ∀ x, f (X.flip x) = f x}
  zero_mem' _ := rfl
  add_mem' hf hg x := by
    change (_ : Coeff) + _ = _ + _
    rw [hf x, hg x]
  neg_mem' hf x := by
    change -(_ : Coeff) = -_
    rw [hf x]

abbrev Values (X : Test) := (invariantFunctions X)

def restrictValues {X Y : Test} (f : X ⟶ Y) : Values Y →+ Values X where
  toFun h := ⟨h.val ∘ f, fun x => by
    change h.val (f (X.flip x)) = h.val (f x)
    rw [(f : Equivariant X Y).equivariant]
    exact h.property (f x)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev Fiber (X : Test) := SingleObj (Multiplicative (Values X))

def fiberFunctor : Testᵒᵖ ⥤ Cat where
  obj X := Cat.of (Fiber X.unop)
  map f := (SingleObj.mapHom _ _ (restrictValues f.unop).toMultiplicative).toCatHom
  map_id X := by
    ext : 1
    exact SingleObj.mapHom_id _
  map_comp f g := rfl

def stack : Pseudofunctor (LocallyDiscrete Testᵒᵖ) Cat := fiberFunctor.toPseudofunctor'

abbrev component (X : Test) : stack.obj (.mk (op X)) := SingleObj.star (Multiplicative (Values X))

/-- The isomorphism sheaf between the two restrictions of the unique
object at the terminal test. In the groupoid every morphism is invertible. -/
abbrev diagonalFiber : Testᵒᵖ ⥤ Type where
  obj X := component X.unop ⟶ component X.unop
  map f := TypeCat.ofHom ((stack.map f.toLoc).toFunctor.map)
  map_id _ := by ext a; rfl
  map_comp _ _ := by ext a; rfl

/-- The objects of the fiber product of the atlas with a test: two
arrows into representables and the comparison isomorphism of their
images in the stack. The representable factors are discrete, so this
fiber product has only identity arrows. -/
abbrev atlasFiber (T : Test) : Testᵒᵖ ⥤ Type where
  obj W := (W.unop ⟶ orbitTest) × (W.unop ⟶ T) × diagonalFiber.obj W
  map g := TypeCat.ofHom fun a => ⟨g.unop ≫ a.1, g.unop ≫ a.2.1, diagonalFiber.map g a.2.2⟩
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Prod.ext (Category.id_comp _) <|
      Prod.ext (Category.id_comp _) (CategoryTheory.congr_fun (diagonalFiber.map_id X) a.2.2)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    exact Prod.ext (Category.assoc _ _ _) <|
      Prod.ext (Category.assoc _ _ _) (CategoryTheory.congr_fun (diagonalFiber.map_comp f g) a.2.2)

/-- The canonical lift of a test to the slice over the terminal object. -/
def toTerminalSlice : Test ⥤ Over terminalTest where
  obj T := Over.mk (terminalMap T)
  map f := Over.homMk f (by rfl)

abbrev nativeDiagonal : Testᵒᵖ ⥤ Type :=
  toTerminalSlice.op ⋙ stack.presheafHom (component terminalTest) (component terminalTest)

/-- Source: https://mathoverflow.net/questions/371041
Question 3, the implication from a representable covering atlas to a
representable diagonal on an arbitrary subcanonical site with pullbacks.
The atlas is the unique stack object over the two-element free orbit.
The diagonal fails on the terminal test at its unique stack object. -/
theorem main :
    HasPullbacks Test ∧ topology.Subcanonical ∧ stack.IsStack topology ∧
    (∀ T (x : stack.obj (.mk (op T))), x = component T) ∧
    (∀ T {x y : stack.obj (.mk (op T))} (f : x ⟶ y), IsIso f) ∧
    (∀ T W : Test, Nonempty ((atlasFiber T).obj (op W) ≃
      (Σ (a : W ⟶ orbitTest) (b : W ⟶ T),
        (stack.map a.op.toLoc).toFunctor.obj (component orbitTest) ≅
          (stack.map b.op.toLoc).toFunctor.obj (component T)))) ∧
    (∀ T, ∃ (V : Test) (p : V ⟶ T) (e : yoneda.obj V ≅ atlasFiber T),
      Sieve.generate (Presieve.singleton p) ∈ topology T ∧
      ∀ (W : Test) (a : W ⟶ V), ((e.hom.app (op W)) a).2.1 = a ≫ p) ∧
    ¬ ∃ V : Test, Nonempty (yoneda.obj V ≅ nativeDiagonal) := by
  sorry

end OMA.S_mo_371041
