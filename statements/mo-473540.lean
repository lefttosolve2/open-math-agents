import Mathlib
/-! # Do automorphisms actually prevent the formation of fine moduli spaces?
https://mathoverflow.net/questions/473540

This formalizes the distinction in the question. The base is terminal, the
fibered category is the constant groupoid with one object and automorphism
group `Multiplicative (ZMod 2)`, and the level structure is the constant
singleton functor on the opposite fiber. Its set of isomorphism classes is
representable, while the level structure is not representable by an object of
the groupoid.
-/
namespace OMA.S_mo_473540
open CategoryTheory
abbrev Base := Discrete Unit
abbrev Fiber := SingleObj (Multiplicative (ZMod 2))
abbrev Classes := Quot (fun X Y : Fiber => Nonempty (X ≅ Y))

def projection : Fiber ⥤ Base where
  obj _ := Discrete.mk ()
  map _ := 𝟙 _

def classesPresheaf : Baseᵒᵖ ⥤ Type := (Functor.const _).obj Classes
def levelStructure : Fiberᵒᵖ ⥤ Type := (Functor.const _).obj Unit

def fiberRepresented : Prop := ∃ E : Fiber, Nonempty (levelStructure ≅ yoneda.obj E)

/-- Isomorphism classes give a fine moduli functor in the old set-valued
style, but the singleton level structure is not represented in the fibered
style: automorphisms obstruct the required natural isomorphism. -/
theorem main :
    (∃ M : Base, Nonempty (classesPresheaf ≅ yoneda.obj M)) ∧
      ¬ fiberRepresented := by sorry
end OMA.S_mo_473540
