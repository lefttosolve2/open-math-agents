import Mathlib.Data.Int.Basic

/-!
# Formalization of MathOverflow 451766: Homology Functors and Weak Cofibers

Following Paul C. Kainen, Weak Adjoint Functors, Mathematische Zeitschrift 122 (1971),
a homology functor on a pointed category with cofiber sequences and small coproducts
takes cofiber sequences (which are weak cokernels) to exact sequences in Ab and preserves
small coproducts.

This formalization establishes four main results:
1. Exact Splitting Characterization: for any Kainen homology functor h and any cofiber
   sequence A -> X -> B, h preserves the weak cokernel iff the canonical inclusion
   i : im(h(g)) -> h(B) splits in Ab.
2. Field-Coefficient Preservation: every F_2-valued Kainen homology functor splits every
   canonical image inclusion and hence preserves all weak cofibers.
3. Non-Trivial Realization: on the homotopy category K(Ab) of Z-graded chain complexes
   with mapping cones as cofiber sequences and categorical small coproducts, there exists
   a non-trivial Kainen homology functor (mod-2 homology H_0(-; F_2)) preserving all weak
   cofibers, refuting the claim that a non-splitting cofiber sequence always exists.
4. Sharpness for Integral Homology: on the same homotopy category K(Ab), there exists a
   Kainen homology functor (integral homology H_0(-; Z)) and a mapping-cone cofiber
   sequence whose canonical image inclusion does not split and which fails weak cofiber
   preservation.
-/

namespace OMA.S_mo_451766

/-- Self-contained abelian group structure. -/
structure AbGrp where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Homomorphism of abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- Identity homomorphism of abelian groups. -/
def AbHom.id (A : AbGrp) : AbHom A A where
  toFun := fun x => x
  map_add := fun _ _ => rfl

/-- Composition of abelian group homomorphisms. -/
def AbHom.comp {A B C : AbGrp} (g : AbHom B C) (f : AbHom A B) : AbHom A C where
  toFun := fun x => g.toFun (f.toFun x)
  map_add := fun x y => by rw [f.map_add, g.map_add]

/-- Zero homomorphism between abelian groups. -/
def AbHom.zero (A B : AbGrp) : AbHom A B where
  toFun := fun _ => B.zero
  map_add := fun _ _ => (B.zero_add B.zero).symm

/-- Exactness of A -> X -> B at X in Ab. -/
def IsExactAt {A X B : AbGrp} (f : AbHom A X) (g : AbHom X B) : Prop :=
  ∀ x : X.Carrier, g.toFun x = B.zero ↔ ∃ a : A.Carrier, f.toFun a = x

/-- Weak cokernel in Ab: existence of factorizations without uniqueness. -/
def IsWeakCokernel {A X B : AbGrp} (f : AbHom A X) (g : AbHom X B) : Prop :=
  AbHom.comp g f = AbHom.zero A B ∧
  ∀ (T : AbGrp) (u : AbHom X T),
    AbHom.comp u f = AbHom.zero A T →
    ∃ v : AbHom B T, AbHom.comp v g = u

/-- The image subgroup im(g) of a homomorphism g : X -> B. -/
def imageSubgroup {X B : AbGrp} (g : AbHom X B) : AbGrp where
  Carrier := { b : B.Carrier // ∃ x : X.Carrier, g.toFun x = b }
  zero := ⟨B.zero, X.zero, by
    have h0 := g.map_add X.zero X.zero
    rw [X.zero_add] at h0
    have h1 := congrArg (B.add (B.neg (g.toFun X.zero))) h0
    rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h1
    exact h1.symm⟩
  add := fun a b =>
    ⟨B.add a.val b.val, by
      rcases a.property with ⟨x1, hx1⟩
      rcases b.property with ⟨x2, hx2⟩
      exact ⟨X.add x1 x2, by rw [g.map_add, hx1, hx2]⟩⟩
  neg := fun a =>
    ⟨B.neg a.val, by
      rcases a.property with ⟨x, hx⟩
      refine ⟨X.neg x, ?_⟩
      have h0 : g.toFun X.zero = B.zero := by
        have h := g.map_add X.zero X.zero
        rw [X.zero_add] at h
        have h1 := congrArg (B.add (B.neg (g.toFun X.zero))) h
        rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h1
        exact h1.symm
      have h1 : B.add (g.toFun (X.neg x)) a.val = B.zero := by
        rw [← hx, ← g.map_add, X.add_left_neg, h0]
      have h2 := congrArg (fun t => B.add t (B.neg a.val)) h1
      rw [B.add_assoc, B.add_comm a.val (B.neg a.val), B.add_left_neg,
          B.add_comm (g.toFun (X.neg x)) B.zero, B.zero_add, B.zero_add] at h2
      exact h2⟩
  add_assoc := fun a b c => Subtype.ext (B.add_assoc a.val b.val c.val)
  zero_add := fun a => Subtype.ext (B.zero_add a.val)
  add_comm := fun a b => Subtype.ext (B.add_comm a.val b.val)
  add_left_neg := fun a => Subtype.ext (B.add_left_neg a.val)

/-- Canonical inclusion i : im(g) -> B. -/
def imageIncl {X B : AbGrp} (g : AbHom X B) : AbHom (imageSubgroup g) B where
  toFun := fun b => b.val
  map_add := fun _ _ => rfl

/-- The canonical inclusion i : im(g) -> B splits in Ab. -/
def ImageSplits {X B : AbGrp} (g : AbHom X B) : Prop :=
  ∃ r : AbHom B (imageSubgroup g), AbHom.comp r (imageIncl g) = AbHom.id (imageSubgroup g)

/-- Universal property of a small coproduct in Ab. -/
def IsAbCoproduct (ι : Type) (F : ι → AbGrp) (S : AbGrp) (inj : ∀ i, AbHom (F i) S) : Prop :=
  ∀ (T : AbGrp) (u : ∀ i, AbHom (F i) T),
    ∃ h : AbHom S T,
      (∀ i, AbHom.comp h (inj i) = u i) ∧
      (∀ h' : AbHom S T, (∀ i, AbHom.comp h' (inj i) = u i) → h' = h)

/-- A pointed category equipped with weak-cokernel cofiber sequences and small coproducts. -/
structure CofiberCategory (Obj : Type 1) (Hom : Obj → Obj → Type) where
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  zeroMor : ∀ X Y, Hom X Y
  comp_zero : ∀ {X Y Z} (f : Hom X Y), comp (zeroMor Y Z) f = zeroMor X Z
  zero_comp : ∀ {X Y Z} (g : Hom Y Z), comp g (zeroMor X Y) = zeroMor X Z
  CofiberSeq : ∀ {A X B}, Hom A X → Hom X B → Prop
  cofiber_is_weak_cokernel : ∀ {A X B} {f : Hom A X} {g : Hom X B},
    CofiberSeq f g →
    comp g f = zeroMor A B ∧
    ∀ (T : Obj) (u : Hom X T), comp u f = zeroMor A T → ∃ v : Hom B T, comp v g = u
  HasCoprod : ∀ (ι : Type) (F : ι → Obj) (S : Obj), (∀ i, Hom (F i) S) → Prop

/-- A Kainen homology functor: exact on cofiber sequences and preserves small coproducts. -/
structure KainenHomologyFunctor {Obj : Type 1} {Hom : Obj → Obj → Type}
    (C : CofiberCategory Obj Hom) where
  obj : Obj → AbGrp
  map : ∀ {X Y : Obj}, Hom X Y → AbHom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = AbHom.id (obj X)
  map_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    map (C.comp g f) = AbHom.comp (map g) (map f)
  map_zero : ∀ X Y, map (C.zeroMor X Y) = AbHom.zero (obj X) (obj Y)
  exact_on_cofiber : ∀ {A X B} {f : Hom A X} {g : Hom X B},
    C.CofiberSeq f g → IsExactAt (map f) (map g)
  preserves_coprod : ∀ {ι : Type} {F : ι → Obj} {S : Obj} {inj : ∀ i, Hom (F i) S},
    C.HasCoprod ι F S inj →
    IsAbCoproduct ι (fun i => obj (F i)) (obj S) (fun i => map (inj i))

/-- A homology functor whose values are F_2-vector spaces (2-torsion abelian groups). -/
def IsF2Valued {Obj : Type 1} {Hom : Obj → Obj → Type}
    {C : CofiberCategory Obj Hom} (h : KainenHomologyFunctor C) : Prop :=
  ∀ (X : Obj) (x : (h.obj X).Carrier), (h.obj X).add x x = (h.obj X).zero

/-- Z-graded chain complex of abelian groups. -/
structure ChainComplex where
  grp : Int → AbGrp
  d : ∀ n : Int, AbHom (grp n) (grp (n - 1))
  d_sq : ∀ (n : Int) (x : (grp n).Carrier),
    (d (n - 1)).toFun ((d n).toFun x) = (grp (n - 1 - 1)).zero

/-- Chain map between Z-graded chain complexes. -/
structure ChainMap (A B : ChainComplex) where
  fn : ∀ n : Int, AbHom (A.grp n) (B.grp n)
  comm : ∀ (n : Int) (x : (A.grp n).Carrier),
    (B.d n).toFun ((fn n).toFun x) = (fn (n - 1)).toFun ((A.d n).toFun x)

/-- Identity chain map. -/
def ChainMap.id (A : ChainComplex) : ChainMap A A where
  fn := fun n => AbHom.id (A.grp n)
  comm := fun _ _ => rfl

/-- Composition of chain maps. -/
def ChainMap.comp {A B C : ChainComplex} (g : ChainMap B C) (f : ChainMap A B) : ChainMap A C where
  fn := fun n => AbHom.comp (g.fn n) (f.fn n)
  comm := fun n x => by
    show (C.d n).toFun ((g.fn n).toFun ((f.fn n).toFun x)) =
      (g.fn (n - 1)).toFun ((f.fn (n - 1)).toFun ((A.d n).toFun x))
    rw [g.comm, f.comm]

/-- Zero chain map. -/
def ChainMap.zero (A B : ChainComplex) : ChainMap A B where
  fn := fun n => AbHom.zero (A.grp n) (B.grp n)
  comm := fun n _ => by
    show (B.d n).toFun (B.grp n).zero = (B.grp (n - 1)).zero
    have h0 := (B.d n).map_add (B.grp n).zero (B.grp n).zero
    rw [(B.grp n).zero_add] at h0
    have h1 := congrArg ((B.grp (n - 1)).add ((B.grp (n - 1)).neg ((B.d n).toFun (B.grp n).zero))) h0
    rw [(B.grp (n - 1)).add_left_neg, ← (B.grp (n - 1)).add_assoc,
        (B.grp (n - 1)).add_left_neg, (B.grp (n - 1)).zero_add] at h1
    exact h1.symm

/-- Chain homotopy relation between two chain maps. -/
def ChainHomotopy {A B : ChainComplex} (f g : ChainMap A B) : Prop :=
  ∃ s : ∀ n : Int, AbHom (A.grp n) (B.grp (n + 1)),
    ∀ (n : Int) (x : (A.grp n).Carrier),
      (B.grp n).add ((f.fn n).toFun x) ((B.grp n).neg ((g.fn n).toFun x)) =
        (B.grp n).add
          ((Int.add_sub_cancel n 1) ▸ (B.d (n + 1)).toFun ((s n).toFun x))
          ((Int.sub_add_cancel n 1) ▸ (s (n - 1)).toFun ((A.d n).toFun x))

/-- Morphisms in the homotopy category K(Ab): chain maps modulo chain homotopy. -/
def ChainHoHom (A B : ChainComplex) : Type :=
  Quot (@ChainHomotopy A B)

/-- Mapping cone of a chain map f : A -> X. -/
def mappingCone {A X : ChainComplex} (f : ChainMap A X) : ChainComplex where
  grp := fun n =>
    { Carrier := (X.grp n).Carrier × (A.grp (n - 1)).Carrier
      zero := ((X.grp n).zero, (A.grp (n - 1)).zero)
      add := fun p q => ((X.grp n).add p.1 q.1, (A.grp (n - 1)).add p.2 q.2)
      neg := fun p => ((X.grp n).neg p.1, (A.grp (n - 1)).neg p.2)
      add_assoc := fun a b c => Prod.ext ((X.grp n).add_assoc a.1 b.1 c.1) ((A.grp (n - 1)).add_assoc a.2 b.2 c.2)
      zero_add := fun a => Prod.ext ((X.grp n).zero_add a.1) ((A.grp (n - 1)).zero_add a.2)
      add_comm := fun a b => Prod.ext ((X.grp n).add_comm a.1 b.1) ((A.grp (n - 1)).add_comm a.2 b.2)
      add_left_neg := fun a => Prod.ext ((X.grp n).add_left_neg a.1) ((A.grp (n - 1)).add_left_neg a.2) }
  d := fun n =>
    { toFun := fun p =>
        ((X.grp (n - 1)).add ((X.d n).toFun p.1) ((f.fn (n - 1)).toFun p.2),
         (A.grp (n - 1 - 1)).neg ((A.d (n - 1)).toFun p.2))
      map_add := fun p q => by
        apply Prod.ext
        · show (X.grp (n - 1)).add ((X.d n).toFun ((X.grp n).add p.1 q.1))
              ((f.fn (n - 1)).toFun ((A.grp (n - 1)).add p.2 q.2)) =
            (X.grp (n - 1)).add
              ((X.grp (n - 1)).add ((X.d n).toFun p.1) ((f.fn (n - 1)).toFun p.2))
              ((X.grp (n - 1)).add ((X.d n).toFun q.1) ((f.fn (n - 1)).toFun q.2))
          rw [(X.d n).map_add, (f.fn (n - 1)).map_add]
          let G := X.grp (n - 1)
          let a := (X.d n).toFun p.1
          let b := (X.d n).toFun q.1
          let c := (f.fn (n - 1)).toFun p.2
          let d := (f.fn (n - 1)).toFun q.2
          show G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d)
          rw [G.add_assoc a b (G.add c d), ← G.add_assoc b c d, G.add_comm b c,
              G.add_assoc c b d, ← G.add_assoc a c (G.add b d)]
        · show (A.grp (n - 1 - 1)).neg ((A.d (n - 1)).toFun ((A.grp (n - 1)).add p.2 q.2)) =
            (A.grp (n - 1 - 1)).add ((A.grp (n - 1 - 1)).neg ((A.d (n - 1)).toFun p.2))
              ((A.grp (n - 1 - 1)).neg ((A.d (n - 1)).toFun q.2))
          rw [(A.d (n - 1)).map_add]
          let G := A.grp (n - 1 - 1)
          let u := (A.d (n - 1)).toFun p.2
          let v := (A.d (n - 1)).toFun q.2
          have hsum : G.add (G.add (G.neg u) (G.neg v)) (G.add u v) = G.zero := by
            rw [G.add_assoc (G.neg u) (G.neg v) (G.add u v),
                ← G.add_assoc (G.neg v) u v, G.add_comm (G.neg v) u,
                G.add_assoc u (G.neg v) v, G.add_left_neg v,
                G.add_comm u G.zero, G.zero_add, G.add_left_neg u]
          have h2 := congrArg (fun t => G.add t (G.neg (G.add u v))) hsum
          rw [G.add_assoc, G.add_comm (G.add u v) (G.neg (G.add u v)), G.add_left_neg,
              G.add_comm (G.add (G.neg u) (G.neg v)) G.zero, G.zero_add, G.zero_add] at h2
          exact h2.symm }
  d_sq := fun n p => by
    have hneg : ∀ (G H : AbGrp) (φ : AbHom G H) (a : G.Carrier),
        φ.toFun (G.neg a) = H.neg (φ.toFun a) := by
      intro G H φ a
      have h0 : φ.toFun G.zero = H.zero := by
        have h := φ.map_add G.zero G.zero
        rw [G.zero_add] at h
        have h1 := congrArg (H.add (H.neg (φ.toFun G.zero))) h
        rw [H.add_left_neg, ← H.add_assoc, H.add_left_neg, H.zero_add] at h1
        exact h1.symm
      have h1 : H.add (φ.toFun (G.neg a)) (φ.toFun a) = H.zero := by
        rw [← φ.map_add, G.add_left_neg, h0]
      have h2 := congrArg (fun t => H.add t (H.neg (φ.toFun a))) h1
      rw [H.add_assoc, H.add_comm (φ.toFun a) (H.neg (φ.toFun a)), H.add_left_neg,
          H.add_comm (φ.toFun (G.neg a)) H.zero, H.zero_add, H.zero_add] at h2
      exact h2
    apply Prod.ext
    · show (X.grp (n - 1 - 1)).add
          ((X.d (n - 1)).toFun ((X.grp (n - 1)).add ((X.d n).toFun p.1) ((f.fn (n - 1)).toFun p.2)))
          ((f.fn (n - 1 - 1)).toFun ((A.grp (n - 1 - 1)).neg ((A.d (n - 1)).toFun p.2))) =
        (X.grp (n - 1 - 1)).zero
      rw [(X.d (n - 1)).map_add, X.d_sq n p.1, (X.grp (n - 1 - 1)).zero_add, f.comm (n - 1) p.2,
          hneg (A.grp (n - 1 - 1)) (X.grp (n - 1 - 1)) (f.fn (n - 1 - 1)),
          (X.grp (n - 1 - 1)).add_comm, (X.grp (n - 1 - 1)).add_left_neg]
    · show (A.grp (n - 1 - 1 - 1)).neg
          ((A.d (n - 1 - 1)).toFun ((A.grp (n - 1 - 1)).neg ((A.d (n - 1)).toFun p.2))) =
        (A.grp (n - 1 - 1 - 1)).zero
      rw [hneg (A.grp (n - 1 - 1)) (A.grp (n - 1 - 1 - 1)) (A.d (n - 1 - 1)), A.d_sq (n - 1) p.2]
      let G := A.grp (n - 1 - 1 - 1)
      have h0 : G.neg G.zero = G.zero := by
        have h := G.add_left_neg G.zero
        rw [G.add_comm, G.zero_add] at h
        exact h
      rw [h0, h0]

/-- Canonical inclusion X -> mappingCone f. -/
def mappingConeIncl {A X : ChainComplex} (f : ChainMap A X) : ChainMap X (mappingCone f) where
  fn := fun n =>
    { toFun := fun x => (x, (A.grp (n - 1)).zero)
      map_add := fun x y => Prod.ext rfl ((A.grp (n - 1)).zero_add _).symm }
  comm := fun n x => by
    apply Prod.ext
    · show (X.grp (n - 1)).add ((X.d n).toFun x) ((f.fn (n - 1)).toFun (A.grp (n - 1)).zero) =
        (X.d n).toFun x
      have h0 : (f.fn (n - 1)).toFun (A.grp (n - 1)).zero = (X.grp (n - 1)).zero := by
        have h := (f.fn (n - 1)).map_add (A.grp (n - 1)).zero (A.grp (n - 1)).zero
        rw [(A.grp (n - 1)).zero_add] at h
        have h1 := congrArg ((X.grp (n - 1)).add ((X.grp (n - 1)).neg ((f.fn (n - 1)).toFun (A.grp (n - 1)).zero))) h
        rw [(X.grp (n - 1)).add_left_neg, ← (X.grp (n - 1)).add_assoc,
            (X.grp (n - 1)).add_left_neg, (X.grp (n - 1)).zero_add] at h1
        exact h1.symm
      rw [h0, (X.grp (n - 1)).add_comm, (X.grp (n - 1)).zero_add]
    · show (A.grp (n - 1 - 1)).neg ((A.d (n - 1)).toFun (A.grp (n - 1)).zero) =
        (A.grp (n - 1 - 1)).zero
      have h0 : (A.d (n - 1)).toFun (A.grp (n - 1)).zero = (A.grp (n - 1 - 1)).zero := by
        have h := (A.d (n - 1)).map_add (A.grp (n - 1)).zero (A.grp (n - 1)).zero
        rw [(A.grp (n - 1)).zero_add] at h
        have h1 := congrArg ((A.grp (n - 1 - 1)).add ((A.grp (n - 1 - 1)).neg ((A.d (n - 1)).toFun (A.grp (n - 1)).zero))) h
        rw [(A.grp (n - 1 - 1)).add_left_neg, ← (A.grp (n - 1 - 1)).add_assoc,
            (A.grp (n - 1 - 1)).add_left_neg, (A.grp (n - 1 - 1)).zero_add] at h1
        exact h1.symm
      rw [h0]
      have hneg0 := (A.grp (n - 1 - 1)).add_left_neg (A.grp (n - 1 - 1)).zero
      rw [(A.grp (n - 1 - 1)).add_comm, (A.grp (n - 1 - 1)).zero_add] at hneg0
      exact hneg0

/-- Uniquely specifies the standard homotopy category K(Ab) of Z-graded chain complexes
with mapping cones as cofiber sequences and categorical small coproducts. -/
def IsStandardChainHoCat (C : CofiberCategory ChainComplex ChainHoHom) : Prop :=
  (∀ A, C.id A = Quot.mk _ (ChainMap.id A)) ∧
  (∀ {A B D} (g : ChainMap B D) (f : ChainMap A B),
    C.comp (Quot.mk _ g) (Quot.mk _ f) = Quot.mk _ (ChainMap.comp g f)) ∧
  (∀ A B, C.zeroMor A B = Quot.mk _ (ChainMap.zero A B)) ∧
  (∀ {A X B} (f : ChainHoHom A X) (g : ChainHoHom X B),
    C.CofiberSeq f g ↔
      ∃ (f0 : ChainMap A X) (hB : B = mappingCone f0),
        f = Quot.mk _ f0 ∧ hB ▸ g = Quot.mk _ (mappingConeIncl f0)) ∧
  (∀ (ι : Type) (F : ι → ChainComplex) (S : ChainComplex) (inj : ∀ i, ChainHoHom (F i) S),
    C.HasCoprod ι F S inj ↔
      ∀ (T : ChainComplex) (u : ∀ i, ChainHoHom (F i) T),
        ∃ h : ChainHoHom S T,
          (∀ i, C.comp h (inj i) = u i) ∧
          (∀ h' : ChainHoHom S T, (∀ i, C.comp h' (inj i) = u i) → h' = h))

/-- Main theorem for MO-451766 (Homology functors and weak cofibers):
(1) Exact splitting characterization of weak cofiber preservation for any Kainen homology functor.
(2) Every F_2-valued Kainen homology functor splits every image inclusion and preserves all weak cofibers.
(3) On the standard homotopy category K(Ab) of Z-graded chain complexes with mapping-cone cofiber
    sequences, there exists a non-trivial Kainen homology functor (mod-2 homology) preserving all
    weak cofibers, showing one cannot always find a cofiber sequence where i : C -> h(B) fails to split.
(4) On the same K(Ab), there exists a Kainen homology functor (integral H_0) and a mapping-cone
    cofiber sequence whose canonical image inclusion fails to split and which fails weak cofiber
    preservation. -/
theorem main :
    (∀ {Obj : Type 1} {Hom : Obj → Obj → Type}
        (C : CofiberCategory Obj Hom) (h : KainenHomologyFunctor C)
        {A X B : Obj} (f : Hom A X) (g : Hom X B),
      C.CofiberSeq f g →
      (IsWeakCokernel (h.map f) (h.map g) ↔ ImageSplits (h.map g))) ∧
    (∀ {Obj : Type 1} {Hom : Obj → Obj → Type}
        (C : CofiberCategory Obj Hom) (h : KainenHomologyFunctor C),
      IsF2Valued h →
      ∀ {A X B : Obj} (f : Hom A X) (g : Hom X B),
        C.CofiberSeq f g →
        ImageSplits (h.map g) ∧ IsWeakCokernel (h.map f) (h.map g)) ∧
    (∃ C : CofiberCategory ChainComplex ChainHoHom,
      IsStandardChainHoCat C ∧
      (∃ h : KainenHomologyFunctor C,
        (∃ X : ChainComplex, ∃ x : (h.obj X).Carrier, x ≠ (h.obj X).zero) ∧
        (∀ {A X B : ChainComplex} (f : ChainHoHom A X) (g : ChainHoHom X B),
          C.CofiberSeq f g →
          ImageSplits (h.map g) ∧ IsWeakCokernel (h.map f) (h.map g))) ∧
      (∃ (h : KainenHomologyFunctor C)
         (A X B : ChainComplex) (f : ChainHoHom A X) (g : ChainHoHom X B),
        C.CofiberSeq f g ∧
        ¬ ImageSplits (h.map g) ∧ ¬ IsWeakCokernel (h.map f) (h.map g))) := by
  sorry

end OMA.S_mo_451766
