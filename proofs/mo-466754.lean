import OMAStatements.S_mo_466754

/-!
Counterexample by Lozio.

Use the writer construction for the group of order two in the first
component and the identity in the second. An algebra with empty second
component admits arbitrary first-component maps out of it. Consequently
product with (1, ∅) makes the first component visible as an ordinary set.
If this product had a right adjoint, every Boolean coloring of the first
component would have the same fibers as an algebra homomorphism there.
A free algebra on two generators gives a coloring violating this.
-/

open CategoryTheory CategoryTheory.Limits OMA.S_mo_466754

namespace Lozio

def both : Type × Type ⥤ Type where
  obj A := A.1 × A.2
  map f := ↾fun a => (f.1 a.1, f.2 a.2)
  map_id _ := rfl
  map_comp _ _ := rfl

def diagonalAdj : diagonal ⊣ both :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X A =>
        { toFun := fun h => ↾fun x => (h.1 x, h.2 x)
          invFun := fun k => (↾fun x => (k x).1, ↾fun x => (k x).2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by intros; rfl }

def writer : Type ⥤ Type × Type where
  obj X := (X × Bool, X)
  map f := (↾fun a => (f a.1, a.2), f)
  map_id _ := rfl
  map_comp _ _ := rfl

def readout : Type × Type ⥤ Type where
  obj A := (Bool → A.1) × A.2
  map f := ↾fun a => (fun b => f.1 (a.1 b), f.2 a.2)
  map_id _ := rfl
  map_comp _ _ := rfl

def writerAdj : writer ⊣ readout :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X A =>
        { toFun := fun h => ↾fun x => (fun b => h.1 (x, b), h.2 x)
          invFun := fun k => (↾fun a => (k a.1).1 a.2, ↾fun x => (k x).2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := by intros; rfl
      homEquiv_naturality_right := by intros; rfl }

def liftWriter {X Y : Type} (f : diagonal.obj X ⟶ writer.obj Y) :
    writer.obj X ⟶ writer.obj Y :=
  (↾fun a => ((f.1 a.1).1, (f.1 a.1).2 ^^ a.2), f.2)

def M : Relative where
  T := writer
  η :=
    { app := fun X => (↾fun x => (x,false), 𝟙 X)
      naturality := by intros; rfl }
  extend := liftWriter
  unit_left := by
    intro X Y f
    refine CategoryTheory.Prod.hom_ext ?_ rfl
    apply ConcreteCategory.hom_ext
    intro x
    change ((f.1 x).1, (f.1 x).2 ^^ false) = f.1 x
    rw [Bool.xor_false]
    rfl
  unit_right := by
    intro X
    refine CategoryTheory.Prod.hom_ext ?_ rfl
    apply ConcreteCategory.hom_ext
    rintro ⟨x,b⟩
    change (x, false ^^ b) = (x,b)
    rw [Bool.false_xor]
  assoc := by
    intro X Y Z f g
    refine CategoryTheory.Prod.hom_ext ?_ rfl
    apply ConcreteCategory.hom_ext
    rintro ⟨x,b⟩
    exact congrArg (fun t => ((g.1 (f.1 x).1).1,t))
      (Bool.xor_assoc (g.1 (f.1 x).1).2 (f.1 x).2 b).symm
  induced := by
    intro X Y f
    refine CategoryTheory.Prod.hom_ext ?_ rfl
    apply ConcreteCategory.hom_ext
    rintro ⟨x,b⟩
    change (f x,b) = (f x,false ^^ b)
    rw [Bool.false_xor]

abbrev EM := OMA.S_mo_466754.Algebra M

def free (X : Type) : EM where
  A := M.T.obj X
  act := M.extend
  unit := M.unit_left
  assoc := M.assoc

def bare (X : Type) : EM where
  A := (X, Empty)
  act f := (↾fun p => f.1 p.1, f.2)
  unit := by intros; rfl
  assoc := by intros; rfl

def first {A B : EM} (h : A ⟶ B) : A.A.1 → B.A.1 := fun x => h.val.1 x

lemma first_comp {A B C : EM} (f : A ⟶ B) (g : B ⟶ C) (x : A.A.1) :
    first (f ≫ g) x = first g (first f x) := rfl

lemma extEmpty {A B : EM} (e : A.A.2 → Empty) {f g : A ⟶ B}
    (h : ∀ a, first f a = first g a) : f = g := by
  apply Subtype.ext
  apply CategoryTheory.Prod.hom_ext
  · exact ConcreteCategory.hom_ext _ _ h
  · apply ConcreteCategory.hom_ext
    intro x
    exact (e x).elim

def arbitraryFirst {A B : EM} (e : A.A.2 → Empty) (f : A.A.1 → B.A.1) : A ⟶ B :=
  ⟨(↾f, ↾fun a => (e a).elim), by
    intro X g
    apply CategoryTheory.Prod.hom_ext
    · apply ConcreteCategory.hom_ext
      intro t
      exact (e (g.2 t.1)).elim
    · apply ConcreteCategory.hom_ext
      intro x
      exact (e (g.2 x)).elim⟩

abbrev probe := bare Unit
abbrev colors := bare Bool
abbrev generators := free Bool

def point {A : EM} (x : A.A.1) : probe ⟶ A :=
  arbitraryFirst id (fun _ => x)

lemma probe_eq {A B : EM} (f : A ⟶ B) (a b : A.A.1) :
    point a ≫ f = point b ≫ f ↔ first f a = first f b := by
  constructor
  · intro h
    exact congrArg (fun z : probe ⟶ B => first z ()) h
  · intro h
    exact extEmpty id (fun _ => h)

def label (b : Bool) : diagonal.obj Unit ⟶ generators.A :=
  (↾fun _ => (b, false), ↾fun _ => false)

lemma respectsFlip {B : EM} (h : generators ⟶ B)
    (h0 : first h (false,false) = first h (true,false)) :
    first h (false,true) = first h (true,true) := by
  have he : label false ≫ h.val = label true ≫ h.val := by
    refine CategoryTheory.Prod.hom_ext ?_ rfl
    apply ConcreteCategory.hom_ext
    intro _
    exact h0
  have ha : generators.act (label false) ≫ h.val = generators.act (label true) ≫ h.val := by
    rw [h.property, h.property, he]
  exact congrArg (fun z : M.T.obj Unit ⟶ B.A => z.1 ((),true)) ha

section

variable [HasBinaryProducts EM]

noncomputable def paint {A : EM} (z : A.A.1 → Bool) : probe ⨯ A ⟶ colors :=
  arbitraryFirst (fun a => (prod.fst (X := probe) (Y := A)).val.2 a)
    (fun t => z (first prod.snd t))

lemma paintPoint {A : EM} (z : A.A.1 → Bool) (x : A.A.1) :
    (prod.functor.obj probe).map (point x) ≫ paint z =
      prod.fst ≫ point (A := colors) (z x) := by
  apply extEmpty (fun a => (prod.fst (X := probe) (Y := probe)).val.2 a)
  intro t
  change z (first prod.snd (first (prod.map (𝟙 probe) (point x)) t)) = z x
  rw [← first_comp, prod.map_snd]
  rfl

lemma paint_eq {A : EM} (z : A.A.1 → Bool) (x y : A.A.1) :
    (prod.functor.obj probe).map (point x) ≫ paint z =
      (prod.functor.obj probe).map (point y) ≫ paint z ↔ z x = z y := by
  rw [paintPoint, paintPoint]
  constructor
  · intro h
    let u : probe ⟶ probe ⨯ probe := prod.lift (𝟙 _) (𝟙 _)
    exact congrArg (fun k : probe ⨯ probe ⟶ colors => first (u ≫ k) ()) h
  · intro h
    rw [h]

lemma obstruction : ¬ (prod.functor.obj probe).IsLeftAdjoint := by
  intro h
  obtain ⟨R,⟨adj⟩⟩ := h.exists_rightAdjoint
  let z : generators.A.1 → Bool := fun a => a.1 && a.2
  let f := (adj.homEquiv generators colors) (paint z)
  have he (x y : generators.A.1) : first f x = first f y ↔ z x = z y := by
    rw [← probe_eq f, ← paint_eq]
    unfold f
    erw [← adj.homEquiv_naturality_left (point x) (paint z),
      ← adj.homEquiv_naturality_left (point y) (paint z)]
    exact (adj.homEquiv _ _).injective.eq_iff
  have hf := (he (false,true) (true,true)).mp
    (respectsFlip f ((he (false,false) (true,false)).mpr rfl))
  exact Bool.false_ne_true hf

end

end Lozio

open Lozio

theorem OMA.solution : type_of% @OMA.S_mo_466754.main := by
  refine ⟨⟨both, ⟨diagonalAdj⟩⟩, M, ⟨readout, ⟨writerAdj⟩⟩, ?_⟩
  rintro ⟨prods, h⟩
  exact obstruction (h probe)
