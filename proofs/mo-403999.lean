import OMAStatements.S_mo_403999

/-!
# Units in the ind and pro constructions without identities

Source: https://mathoverflow.net/questions/403999
Credit: @czm111111

Connectedness of the outgoing arrows makes all choices of a transition
represent the same class. Conversely the identity diagram of a bad
index shape over itself has no endomorphism at all.
-/

noncomputable section
namespace OMA.SemiUnit

open OMA.S_mo_403999

universe u v w z
variable {I : Semi.{u,v}}

def out {i j : I.Obj} (a : I.Hom i j) : Out I i := Quot.mk _ ⟨j, a⟩

lemma extend {i j k : I.Obj} (a : I.Hom i j) (b : I.Hom j k) :
    out a = out (I.mul a b) :=
  Quot.sound ⟨b, rfl⟩

lemma outgoing (i : I.Obj) (x : Out I i) :
    ∃ j, ∃ a : I.Hom i j, x = out a := by
  obtain ⟨⟨j, a⟩, rfl⟩ := Quot.exists_rep x
  exact ⟨j, a, rfl⟩

lemma usual (h : LeftUnits I ∨ CommonExtensions I) : ConnectedOut I := by
  intro i
  rcases h with h | h
  · obtain ⟨e, he⟩ := h i
    have all (x : Out I i) : out e = x := by
      obtain ⟨j, a, rfl⟩ := outgoing i x
      exact (extend e a).trans (congrArg out (he j a))
    exact ⟨⟨out e⟩, ⟨fun x y => (all x).symm.trans (all y)⟩⟩
  · obtain ⟨j, ⟨a⟩⟩ := h.1 i
    refine ⟨⟨out a⟩, ⟨fun x y => ?_⟩⟩
    obtain ⟨k, f, rfl⟩ := outgoing i x
    obtain ⟨l, g, rfl⟩ := outgoing i y
    obtain ⟨t, b, c, e⟩ := h.2 i k l f g
    exact (extend f b).trans ((congrArg out e).trans (extend g c).symm)

variable {P : Semi.{u,v} → Prop} {C : Semi.{w,z}}
  {X Y Z T : System C P} {A B : C.Obj}

lemma represented (x : Col Y A) : ∃ i, ∃ a : C.Hom A (Y.obj i), x = rep Y i a := by
  obtain ⟨⟨i, a⟩, rfl⟩ := Quot.exists_rep x
  exact ⟨i, a, rfl⟩

lemma push {i j : Y.shape.Obj} (a : C.Hom A (Y.obj i)) (t : Y.shape.Hom i j) :
    rep Y i a = rep Y j (C.mul a (Y.map t)) :=
  Quot.sound ⟨t, rfl⟩

lemma arrow_ext {f g : Arrow X Y} (h : ∀ i, f.val i = g.val i) : f = g := by
  cases f
  cases g
  congr
  exact funext h

def pre (a : C.Hom A B) : Col Y B → Col Y A :=
  Quot.lift (fun p : Σ j, C.Hom B (Y.obj j) => rep Y p.1 (C.mul a p.2)) (by
    rintro ⟨i, f⟩ ⟨j, g⟩ ⟨t, h⟩
    dsimp only at t h ⊢
    subst g
    exact Quot.sound ⟨t, C.assoc _ _ _⟩)

lemma pre_rep (a : C.Hom A B) (i : Y.shape.Obj) (b : C.Hom B (Y.obj i)) :
    pre a (rep Y i b) = rep Y i (C.mul a b) := rfl

/-- Evaluate a compatible family on a class at its source. -/
def post (g : Arrow Y Z) : Col Y A → Col Z A :=
  Quot.lift (fun p : Σ j, C.Hom A (Y.obj j) => pre p.2 (g.val p.1)) (by
    rintro ⟨i, a⟩ ⟨j, b⟩ ⟨t, e⟩
    dsimp only at t e ⊢
    subst b
    obtain ⟨k, c, hc⟩ := represented (g.val j)
    rw [g.compat i j t k c hc, hc, pre_rep, pre_rep, C.assoc])

lemma post_rep (g : Arrow Y Z) (i : Y.shape.Obj) (a : C.Hom A (Y.obj i)) :
    post g (rep Y i a) = pre a (g.val i) := rfl

def multiply (f : Arrow X Y) (g : Arrow Y Z) : Arrow X Z where
  val i := post g (f.val i)
  compat := by
    intro i j t l c h
    change post g (f.val j) = rep Z l c at h
    obtain ⟨k, a, ha⟩ := represented (f.val j)
    obtain ⟨m, b, hb⟩ := represented (g.val k)
    change _ = pre (X.map t) (rep Z l c)
    rw [← h, f.compat i j t k a ha, ha, post_rep, post_rep, hb, pre_rep,
      pre_rep, pre_rep, C.assoc]

lemma compute (f : Arrow X Y) (g : Arrow Y Z) : Computes f g (multiply f g) := by
  intro i j k a b ha hb
  change post g (f.val i) = _
  rw [ha, post_rep, hb, pre_rep]

lemma associative (f : Arrow X Y) (g : Arrow Y Z) (h : Arrow Z T) :
    multiply (multiply f g) h = multiply f (multiply g h) := by
  apply arrow_ext
  intro i
  obtain ⟨j, a, ha⟩ := represented (f.val i)
  obtain ⟨k, b, hb⟩ := represented (g.val j)
  obtain ⟨l, c, hc⟩ := represented (h.val k)
  rw [compute _ h i k l _ c (compute f g i j k a b ha hb) hc,
    compute f _ i j l a _ ha (compute g h j k l b c hb hc), C.assoc]

def move (X : System C P) (i : X.shape.Obj) : Out X.shape i → Col X (X.obj i) :=
  Quot.lift (fun a : Σ j, X.shape.Hom i j => rep X a.1 (X.map a.2)) (by
    rintro ⟨j, a⟩ ⟨k, b⟩ ⟨t, h⟩
    dsimp only at t h ⊢
    subst b
    exact Quot.sound ⟨t, (X.map_mul a t).symm⟩)

lemma move_eq (X : System C P) (h : ConnectedOut X.shape) {i j : X.shape.Obj}
    (a : X.shape.Hom i j) : move X i (Classical.choice (h i).1) = rep X j (X.map a) :=
  congrArg (move X i) ((h i).2.elim _ (out a))

def unit (X : System C P) (h : ConnectedOut X.shape) : Arrow X X where
  val i := move X i (Classical.choice (h i).1)
  compat := by
    intro i j t k a e
    change move X j (Classical.choice (h j).1) = rep X k a at e
    change _ = pre (X.map t) (rep X k a)
    rw [← e]
    obtain ⟨l, b, hb⟩ := outgoing j (Classical.choice (h j).1)
    rw [hb, move_eq X h (X.shape.mul t b), X.map_mul]
    rfl

lemma unit_val (X : System C P) (h : ConnectedOut X.shape) {i j : X.shape.Obj}
    (a : X.shape.Hom i j) : (unit X h).val i = rep X j (X.map a) :=
  move_eq _ h a

lemma left_unit (h : ConnectedOut X.shape) (f : Arrow X Y) : multiply (unit X h) f = f := by
  apply arrow_ext
  intro i
  obtain ⟨j, a, _⟩ := outgoing i (Classical.choice (h i).1)
  obtain ⟨k, b, hb⟩ := represented (f.val j)
  exact (compute _ f i j k _ b (unit_val X h a) hb).trans (f.compat i j a k b hb).symm

lemma right_unit (h : ConnectedOut Y.shape) (f : Arrow X Y) : multiply f (unit Y h) = f := by
  apply arrow_ext
  intro i
  obtain ⟨j, a, ha⟩ := represented (f.val i)
  obtain ⟨k, b, _⟩ := outgoing j (Classical.choice (h j).1)
  exact (compute f _ i j k a _ ha (unit_val Y h b)).trans (ha.trans (push a b)).symm

lemma build (h : ∀ I, P I → ConnectedOut I) (C : Semi.{w,z}) :
    IndUnital C P ∧ ProUnital C P := by
  constructor
  · exact ⟨{
      mul := multiply
      computes := compute
      assoc := associative
      unit := fun X => unit X (h _ X.allowed)
      left := fun {X _} f => left_unit (h _ X.allowed) f
      right := fun {_ Y} f => right_unit (h _ Y.allowed) f }⟩
  · exact ⟨{
      mul := fun f g => multiply g f
      computes := fun f g => compute g f
      assoc := fun f g a => (associative a g f).symm
      unit := fun X => unit X (h _ X.allowed)
      left := fun {X _} f => right_unit (h _ X.allowed) f
      right := fun {_ Y} f => left_unit (h _ Y.allowed) f }⟩

/-- The shape may be used as its own seed. -/
def taut (hp : P I) : System I P where
  shape := I
  allowed := hp
  obj i := i
  map f := f
  map_mul _ _ := rfl

/-- Even a single endomorphism of this particular system forces the criterion. -/
lemma forced (hp : P I) (f : Arrow (taut hp) (taut hp)) : ConnectedOut I := by
  intro i
  have all (x : Out I i) : (f.val i : Out I i) = x := by
    obtain ⟨j, a, rfl⟩ := outgoing i x
    obtain ⟨k, b, hb⟩ := represented (f.val j)
    exact (f.compat i j a k b hb).trans (extend a b).symm
  exact ⟨⟨f.val i⟩, ⟨fun x y => (all x).symm.trans (all y)⟩⟩

end OMA.SemiUnit

open OMA.SemiUnit

theorem OMA.solution : type_of% @OMA.S_mo_403999.main := by
  refine ⟨fun _ => usual, fun _ h C => build h C, fun P => ?_⟩
  refine ⟨⟨?_, fun h C => (build h C).1⟩, ⟨?_, fun h C => (build h C).2⟩⟩
  · intro h I hp
    obtain ⟨d⟩ := h I
    exact forced hp (d.unit (taut hp))
  · intro h I hp
    obtain ⟨d⟩ := h I.op
    exact forced hp (d.unit (taut hp))

end
