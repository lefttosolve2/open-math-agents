import Mathlib

/-!
# When do the ind and pro constructions supply units?

Source: https://mathoverflow.net/questions/403999
Credit: @czm111111

We use a semicategory with associative composition, without designated
identities. The indexing shapes can themselves be semicategories. A
diagram preserves composition. The ind hom is the limit over the source
of the colimit over the target of the seed hom sets. Pro uses inverse
systems on the same shapes, i.e. the opposite construction for the
opposite seed. Both use composition of representatives.

There is no condition on the seed for the usual filtered indices or
for strictly directed indices. More precisely a class of shapes works
uniformly for every seed iff, at every index, the outgoing arrows are
nonempty and connected under extensions. The quotient below takes
connected components, allowing arbitrary finite zigzags.
-/

namespace OMA.S_mo_403999

universe u v w z

structure Semi where
  Obj : Type u
  Hom : Obj → Obj → Type v
  mul : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  assoc : ∀ {X Y Z T} (a : Hom X Y) (b : Hom Y Z) (c : Hom Z T),
    mul (mul a b) c = mul a (mul b c)

def Semi.op (C : Semi.{u,v}) : Semi.{u,v} where
  Obj := C.Obj
  Hom X Y := C.Hom Y X
  mul a b := C.mul b a
  assoc a b c := (C.assoc c b a).symm

def Out (I : Semi) (i : I.Obj) :=
  Quot (fun a b : Σ j, I.Hom i j => ∃ t : I.Hom a.1 b.1, I.mul a.2 t = b.2)

def ConnectedOut (I : Semi) : Prop :=
  ∀ i : I.Obj, Nonempty (Out I i) ∧ Subsingleton (Out I i)

/-- Includes all ordinary categories, using the identity arrows. -/
def LeftUnits (I : Semi) : Prop :=
  ∀ i, ∃ e : I.Hom i i, ∀ j (f : I.Hom i j), I.mul e f = f

/-- Includes strict directed orders with a strict common upper bound
for every pair, also when the two indices coincide. -/
def CommonExtensions (I : Semi) : Prop :=
  (∀ i, ∃ j, Nonempty (I.Hom i j)) ∧
    ∀ i j k (f : I.Hom i j) (g : I.Hom i k),
      ∃ t, ∃ a : I.Hom j t, ∃ b : I.Hom k t, I.mul f a = I.mul g b

structure System (C : Semi.{w,z}) (P : Semi.{u,v} → Prop) where
  shape : Semi.{u,v}
  allowed : P shape
  obj : shape.Obj → C.Obj
  map : ∀ {i j}, shape.Hom i j → C.Hom (obj i) (obj j)
  map_mul : ∀ {i j k} (a : shape.Hom i j) (b : shape.Hom j k),
    map (shape.mul a b) = C.mul (map a) (map b)

variable {C : Semi.{w,z}} {P : Semi.{u,v} → Prop}

def Col (Y : System C P) (A : C.Obj) :=
  Quot (fun a b : Σ j, C.Hom A (Y.obj j) =>
    ∃ t : Y.shape.Hom a.1 b.1, C.mul a.2 (Y.map t) = b.2)

def rep (Y : System C P) {A : C.Obj} (j : Y.shape.Obj) (a : C.Hom A (Y.obj j)) :
    Col Y A := Quot.mk _ ⟨j, a⟩

/-- A compatible family of classes in the colimits. -/
structure Arrow (X Y : System C P) where
  val : ∀ i, Col Y (X.obj i)
  compat : ∀ i j (t : X.shape.Hom i j) k (a : C.Hom (X.obj j) (Y.obj k)),
    val j = rep Y k a → val i = rep Y k (C.mul (X.map t) a)

def Computes {X Y Z : System C P} (f : Arrow X Y) (g : Arrow Y Z) (h : Arrow X Z) : Prop :=
  ∀ i j k (a : C.Hom (X.obj i) (Y.obj j)) (b : C.Hom (Y.obj j) (Z.obj k)),
    f.val i = rep Y j a → g.val j = rep Z k b → h.val i = rep Z k (C.mul a b)

/-- Category data on fixed hom types with a prescribed composition rule. -/
structure Units {O : Type*} (E : O → O → Type*)
    (rule : ∀ {X Y Z : O}, E X Y → E Y Z → E X Z → Prop) where
  mul : ∀ {X Y Z}, E X Y → E Y Z → E X Z
  computes : ∀ {X Y Z} (f : E X Y) (g : E Y Z), rule f g (mul f g)
  assoc : ∀ {X Y Z T} (f : E X Y) (g : E Y Z) (h : E Z T),
    mul (mul f g) h = mul f (mul g h)
  unit : ∀ X, E X X
  left : ∀ {X Y} (f : E X Y), mul (unit X) f = f
  right : ∀ {X Y} (f : E X Y), mul f (unit Y) = f

def IndUnital (C : Semi.{w,z}) (P : Semi.{u,v} → Prop) : Prop :=
  Nonempty (Units (O := System C P) Arrow (fun f g h => Computes f g h))

def ProUnital (C : Semi.{w,z}) (P : Semi.{u,v} → Prop) : Prop :=
  Nonempty (Units (O := System C.op P) (fun X Y => Arrow Y X) (fun f g h => Computes g f h))

theorem main :
    (∀ I : Semi.{u,v}, LeftUnits I ∨ CommonExtensions I → ConnectedOut I) ∧
    (∀ (P : Semi.{u,v} → Prop), (∀ I, P I → ConnectedOut I) →
      ∀ C : Semi.{w,z}, IndUnital C P ∧ ProUnital C P) ∧
    (∀ P : Semi.{u,v} → Prop,
      ((∀ C : Semi.{u,v}, IndUnital C P) ↔ ∀ I, P I → ConnectedOut I) ∧
      ((∀ C : Semi.{u,v}, ProUnital C P) ↔ ∀ I, P I → ConnectedOut I)) := by
  sorry

end OMA.S_mo_403999
