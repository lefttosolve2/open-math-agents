import OMAStatements.S_mo_330115

namespace MO330115Proof

open OMA.S_mo_330115

/-! ## Section 1: Basic `RingMod` and Cochain Helpers -/

private lemma rm_add_left_cancel {R : Type} [CommRing R] (M : RingMod R) {x y z : M.Carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private lemma rm_add_right_neg {R : Type} [CommRing R] (M : RingMod R) (x : M.Carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private lemma rm_neg_zero {R : Type} [CommRing R] (M : RingMod R) :
    M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [M.add_zero] at h
  exact h

private lemma rm_neg_neg {R : Type} [CommRing R] (M : RingMod R) (x : M.Carrier) :
    M.neg (M.neg x) = x := by
  apply rm_add_left_cancel M (x := M.neg x)
  rw [rm_add_right_neg, M.add_left_neg]

private lemma rm_neg_add {R : Type} [CommRing R] (M : RingMod R) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply rm_add_left_cancel M (x := M.add x y)
  rw [rm_add_right_neg]; symm
  calc M.add (M.add x y) (M.add (M.neg x) (M.neg y))
      = M.add (M.add x (M.neg x)) (M.add y (M.neg y)) := by
        rw [M.add_assoc, ← M.add_assoc y, M.add_comm y (M.neg x), M.add_assoc (M.neg x), ← M.add_assoc]
    _ = M.zero := by rw [rm_add_right_neg, rm_add_right_neg, M.zero_add]

private lemma rm_sub_zero {R : Type} [CommRing R] (M : RingMod R) (x : M.Carrier) :
    M.sub x M.zero = x := by
  change M.add x (M.neg M.zero) = x
  rw [rm_neg_zero, M.add_zero]

private lemma rm_zero_sub {R : Type} [CommRing R] (M : RingMod R) (x : M.Carrier) :
    M.sub M.zero x = M.neg x := M.zero_add (M.neg x)

private lemma rm_sub_self {R : Type} [CommRing R] (M : RingMod R) (x : M.Carrier) :
    M.sub x x = M.zero := rm_add_right_neg M x

private lemma rm_neg_sub {R : Type} [CommRing R] (M : RingMod R) (x y : M.Carrier) :
    M.neg (M.sub x y) = M.sub y x := by
  change M.neg (M.add x (M.neg y)) = M.add y (M.neg x)
  rw [rm_neg_add, rm_neg_neg, M.add_comm]

private lemma rm_add_sub_cancel {R : Type} [CommRing R] (M : RingMod R) (x y : M.Carrier) :
    M.add (M.sub x y) y = x := by
  change M.add (M.add x (M.neg y)) y = x
  rw [M.add_assoc, M.add_left_neg, M.add_zero]

private lemma rm_sub_add_cancel {R : Type} [CommRing R] (M : RingMod R) (x y : M.Carrier) :
    M.sub (M.add x y) y = x := by
  change M.add (M.add x y) (M.neg y) = x
  rw [M.add_assoc, rm_add_right_neg, M.add_zero]

private lemma rm_sub_add_sub {R : Type} [CommRing R] (M : RingMod R) (x y z : M.Carrier) :
    M.add (M.sub x y) (M.sub y z) = M.sub x z := by
  change M.add (M.add x (M.neg y)) (M.add y (M.neg z)) = M.add x (M.neg z)
  rw [M.add_assoc, ← M.add_assoc (M.neg y), M.add_left_neg, M.zero_add]

private lemma rm_add4 {R : Type} [CommRing R] (M : RingMod R) (a b c d : M.Carrier) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) := by
  rw [M.add_assoc, ← M.add_assoc b, M.add_comm b c, M.add_assoc c, ← M.add_assoc]

private lemma rm_sub_add_distrib {R : Type} [CommRing R] (M : RingMod R) (a b c d : M.Carrier) :
    M.sub (M.add a b) (M.add c d) = M.add (M.sub a c) (M.sub b d) := by
  change M.add (M.add a b) (M.neg (M.add c d)) = M.add (M.add a (M.neg c)) (M.add b (M.neg d))
  rw [rm_neg_add, rm_add4]

private lemma rm_sub_sub_distrib {R : Type} [CommRing R] (M : RingMod R) (a b c d : M.Carrier) :
    M.sub (M.sub a b) (M.sub c d) = M.add (M.sub a c) (M.sub d b) := by
  change M.add (M.add a (M.neg b)) (M.neg (M.add c (M.neg d))) =
    M.add (M.add a (M.neg c)) (M.add d (M.neg b))
  rw [rm_neg_add, rm_neg_neg, rm_add4, M.add_comm (M.neg b) d]

private lemma rm_smul_zero {R : Type} [CommRing R] (M : RingMod R) (r : R) :
    M.smul r M.zero = M.zero := by
  apply rm_add_left_cancel M (x := M.smul r M.zero)
  rw [← M.smul_add, M.zero_add, M.add_zero]

private lemma rm_smul_neg {R : Type} [CommRing R] (M : RingMod R) (r : R) (x : M.Carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply rm_add_left_cancel M (x := M.smul r x)
  rw [← M.smul_add, rm_add_right_neg, rm_smul_zero, rm_add_right_neg]

private lemma rm_smul_sub {R : Type} [CommRing R] (M : RingMod R) (r : R) (x y : M.Carrier) :
    M.smul r (M.sub x y) = M.sub (M.smul r x) (M.smul r y) := by
  change M.smul r (M.add x (M.neg y)) = M.add (M.smul r x) (M.neg (M.smul r y))
  rw [M.smul_add, rm_smul_neg]

private lemma rlin_map_zero {R : Type} [CommRing R] {M N : RingMod R} (f : RLin M N) :
    f.toFun M.zero = N.zero := by
  apply rm_add_left_cancel N (x := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, N.add_zero]

private lemma rlin_map_neg {R : Type} [CommRing R] {M N : RingMod R} (f : RLin M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply rm_add_left_cancel N (x := f.toFun x)
  rw [← f.map_add, rm_add_right_neg, rlin_map_zero, rm_add_right_neg]

private lemma rlin_map_sub {R : Type} [CommRing R] {M N : RingMod R} (f : RLin M N) (x y : M.Carrier) :
    f.toFun (M.sub x y) = N.sub (f.toFun x) (f.toFun y) := by
  change f.toFun (M.add x (M.neg y)) = N.add (f.toFun x) (N.neg (f.toFun y))
  rw [f.map_add, rlin_map_neg]

private lemma semilin_map_zero {R S : Type} [CommRing R] [CommRing S] {ρ : RingMap R S}
    {M : RingMod R} {N : RingMod S} (f : SemiLin ρ M N) :
    f.toFun M.zero = N.zero := by
  apply rm_add_left_cancel N (x := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, N.add_zero]

private lemma semilin_map_neg {R S : Type} [CommRing R] [CommRing S] {ρ : RingMap R S}
    {M : RingMod R} {N : RingMod S} (f : SemiLin ρ M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply rm_add_left_cancel N (x := f.toFun x)
  rw [← f.map_add, rm_add_right_neg, semilin_map_zero, rm_add_right_neg]

private lemma semilin_map_sub {R S : Type} [CommRing R] [CommRing S] {ρ : RingMap R S}
    {M : RingMod R} {N : RingMod S} (f : SemiLin ρ M N) (x y : M.Carrier) :
    f.toFun (M.sub x y) = N.sub (f.toFun x) (f.toFun y) := by
  change f.toFun (M.add x (M.neg y)) = N.add (f.toFun x) (N.neg (f.toFun y))
  rw [f.map_add, semilin_map_neg]

private lemma eq_cast_add {R : Type} [CommRing R] (E : Complex R) {m1 m2 : Int} (h : m1 = m2)
    (u v : (E.obj m1).Carrier) :
    (h ▸ (E.obj m1).add u v : (E.obj m2).Carrier) = (E.obj m2).add (h ▸ u) (h ▸ v) := by
  subst h; rfl

private lemma eq_cast_neg {R : Type} [CommRing R] (E : Complex R) {m1 m2 : Int} (h : m1 = m2)
    (u : (E.obj m1).Carrier) :
    (h ▸ (E.obj m1).neg u : (E.obj m2).Carrier) = (E.obj m2).neg (h ▸ u) := by
  subst h; rfl

private lemma eq_cast_sub {R : Type} [CommRing R] (E : Complex R) {m1 m2 : Int} (h : m1 = m2)
    (u v : (E.obj m1).Carrier) :
    (h ▸ (E.obj m1).sub u v : (E.obj m2).Carrier) = (E.obj m2).sub (h ▸ u) (h ▸ v) := by
  subst h; rfl

private lemma eq_cast_smul {R : Type} [CommRing R] (E : Complex R) {m1 m2 : Int} (h : m1 = m2)
    (r : R) (u : (E.obj m1).Carrier) :
    (h ▸ (E.obj m1).smul r u : (E.obj m2).Carrier) = (E.obj m2).smul r (h ▸ u) := by
  subst h; rfl

private lemma eq_cast_zero {R : Type} [CommRing R] (E : Complex R) {m1 m2 : Int} (h : m1 = m2) :
    (h ▸ (E.obj m1).zero : (E.obj m2).Carrier) = (E.obj m2).zero := by
  subst h; rfl

private lemma eq_cast_d {R : Type} [CommRing R] (E : Complex R) {m1 m2 : Int}
    (h : m1 = m2) (h1 : m1 + 1 = m2 + 1) (u : (E.obj m1).Carrier) :
    (h1 ▸ (E.d m1).toFun u : (E.obj (m2 + 1)).Carrier) = (E.d m2).toFun (h ▸ u) := by
  subst h; rfl

private lemma eq_cast_chainmap {R : Type} [CommRing R] {E F : Complex R} (φ : ChainMap E F)
    {m1 m2 : Int} (h : m1 = m2) (u : (E.obj m1).Carrier) :
    (h ▸ (φ.f m1).toFun u : (F.obj m2).Carrier) = (φ.f m2).toFun (h ▸ u) := by
  subst h; rfl

private lemma eq_cast_semichain {R S : Type} [CommRing R] [CommRing S] {ρ : RingMap R S}
    {E : Complex R} {F : Complex S} (r : SemiChainMap ρ E F)
    {m1 m2 : Int} (h : m1 = m2) (u : (E.obj m1).Carrier) :
    (h ▸ (r.f m1).toFun u : (F.obj m2).Carrier) = (r.f m2).toFun (h ▸ u) := by
  subst h; rfl

private lemma eq_cast_homotopy {R : Type} [CommRing R] {E F : Complex R}
    {φ ψ : ChainMap E F} (H : ChainHomotopy φ ψ) {m1 m2 : Int}
    (h : m1 = m2) (h1 : m1 + 1 = m2 + 1) (u : (E.obj (m1 + 1)).Carrier) :
    (h ▸ (H.h m1).toFun u : (F.obj m2).Carrier) = (H.h m2).toFun (h1 ▸ u) := by
  subst h; rfl

private lemma eq_cast_semihomotopy {R S : Type} [CommRing R] [CommRing S] {ρ : RingMap R S}
    {E : Complex R} {F : Complex S} {φ ψ : SemiChainMap ρ E F} (H : SemiChainHomotopy φ ψ)
    {m1 m2 : Int} (h : m1 = m2) (h1 : m1 + 1 = m2 + 1) (u : (E.obj (m1 + 1)).Carrier) :
    (h ▸ (H.h m1).toFun u : (F.obj m2).Carrier) = (H.h m2).toFun (h1 ▸ u) := by
  subst h; rfl

private lemma eq_cast_trans {α : Int → Type} {a b c : Int} (h1 : a = b) (h2 : b = c) (x : α a) :
    h2 ▸ (h1 ▸ x) = (h1.trans h2) ▸ x := by
  subst h1; subst h2; rfl

private lemma eq_cast_symm {α : Int → Type} {a b : Int} (h : a = b) (x : α a) :
    h.symm ▸ (h ▸ x) = x := by
  subst h; rfl

/-! ## Section 2: General Abelian Group Complexes, Mapping Cone (`cone2`), and Quasi-Isomorphisms -/

private structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_left_neg : ∀ x, add (neg x) x = zero
  add_comm : ∀ x y, add x y = add y x

private def AbGroup.sub (A : AbGroup) (x y : A.Carrier) : A.Carrier :=
  A.add x (A.neg y)

private lemma ab_add_left_cancel (A : AbGroup) {x y z : A.Carrier}
    (h : A.add x y = A.add x z) : y = z := by
  have h1 := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private lemma ab_add_right_neg (A : AbGroup) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero; rw [A.add_zero] at h; exact h

private lemma ab_neg_neg (A : AbGroup) (x : A.Carrier) : A.neg (A.neg x) = x := by
  apply ab_add_left_cancel A (x := A.neg x); rw [ab_add_right_neg, A.add_left_neg]

private lemma ab_neg_add (A : AbGroup) (x y : A.Carrier) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  apply ab_add_left_cancel A (x := A.add x y)
  rw [ab_add_right_neg]; symm
  calc A.add (A.add x y) (A.add (A.neg x) (A.neg y))
      = A.add (A.add x (A.neg x)) (A.add y (A.neg y)) := by
        rw [A.add_assoc, ← A.add_assoc y, A.add_comm y (A.neg x), A.add_assoc (A.neg x), ← A.add_assoc]
    _ = A.zero := by rw [ab_add_right_neg, ab_add_right_neg, A.zero_add]

private lemma ab_add4 (A : AbGroup) (a b c d : A.Carrier) :
    A.add (A.add a b) (A.add c d) = A.add (A.add a c) (A.add b d) := by
  rw [A.add_assoc, ← A.add_assoc b, A.add_comm b c, A.add_assoc c, ← A.add_assoc]

private lemma ab_sub_zero (A : AbGroup) (x : A.Carrier) : A.sub x A.zero = x := by
  change A.add x (A.neg A.zero) = x; rw [ab_neg_zero, A.add_zero]

private lemma ab_sub_self (A : AbGroup) (x : A.Carrier) : A.sub x x = A.zero :=
  ab_add_right_neg A x

private lemma ab_neg_sub (A : AbGroup) (x y : A.Carrier) : A.neg (A.sub x y) = A.sub y x := by
  change A.neg (A.add x (A.neg y)) = A.add y (A.neg x)
  rw [ab_neg_add, ab_neg_neg, A.add_comm]

private lemma ab_sub_add_cancel (A : AbGroup) (x y : A.Carrier) : A.sub (A.add x y) y = x := by
  change A.add (A.add x y) (A.neg y) = x; rw [A.add_assoc, ab_add_right_neg, A.add_zero]

private lemma ab_add_sub_cancel (A : AbGroup) (x y : A.Carrier) : A.add (A.sub x y) y = x := by
  change A.add (A.add x (A.neg y)) y = x; rw [A.add_assoc, A.add_left_neg, A.add_zero]

private lemma ab_sub_add_distrib (A : AbGroup) (a b c d : A.Carrier) :
    A.sub (A.add a b) (A.add c d) = A.add (A.sub a c) (A.sub b d) := by
  change A.add (A.add a b) (A.neg (A.add c d)) = A.add (A.add a (A.neg c)) (A.add b (A.neg d))
  rw [ab_neg_add, ab_add4]

private lemma ab_sub_sub_distrib (A : AbGroup) (a b c d : A.Carrier) :
    A.sub (A.sub a b) (A.sub c d) = A.add (A.sub a c) (A.sub d b) := by
  change A.add (A.add a (A.neg b)) (A.neg (A.add c (A.neg d))) =
    A.add (A.add a (A.neg c)) (A.add d (A.neg b))
  rw [ab_neg_add, ab_neg_neg, ab_add4, A.add_comm (A.neg b) d]

private structure AbHom (A B : AbGroup) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

private lemma abhom_map_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  apply ab_add_left_cancel B (x := f.toFun A.zero)
  rw [← f.map_add, A.zero_add, B.add_zero]

private lemma abhom_map_neg {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply ab_add_left_cancel B (x := f.toFun x)
  rw [← f.map_add, ab_add_right_neg, abhom_map_zero, ab_add_right_neg]

private lemma abhom_map_sub {A B : AbGroup} (f : AbHom A B) (x y : A.Carrier) :
    f.toFun (A.sub x y) = B.sub (f.toFun x) (f.toFun y) := by
  change f.toFun (A.add x (A.neg y)) = B.add (f.toFun x) (B.neg (f.toFun y))
  rw [f.map_add, abhom_map_neg]

private structure AbComplex where
  obj : Int → AbGroup
  d : ∀ n : Int, AbHom (obj n) (obj (n + 1))
  d_sq : ∀ (n : Int) (x : (obj n).Carrier), (d (n + 1)).toFun ((d n).toFun x) = (obj (n + 1 + 1)).zero

private def AbCocycle (E : AbComplex) (n : Int) (x : (E.obj n).Carrier) : Prop :=
  (E.d n).toFun x = (E.obj (n + 1)).zero

private def AbCoboundary (E : AbComplex) (n : Int) (y : (E.obj (n + 1)).Carrier) : Prop :=
  ∃ x : (E.obj n).Carrier, (E.d n).toFun x = y

private structure AbChainMap (E F : AbComplex) where
  f : ∀ n : Int, AbHom (E.obj n) (F.obj n)
  comm : ∀ (n : Int) (x : (E.obj n).Carrier),
    (F.d n).toFun ((f n).toFun x) = (f (n + 1)).toFun ((E.d n).toFun x)

private def AbChainMap.IsQuasiIso {E F : AbComplex} (φ : AbChainMap E F) : Prop :=
  (∀ (n : Int) (x : (E.obj (n + 1)).Carrier),
    AbCocycle E (n + 1) x → AbCoboundary F n ((φ.f (n + 1)).toFun x) → AbCoboundary E n x) ∧
  (∀ (n : Int) (y : (F.obj (n + 1)).Carrier),
    AbCocycle F (n + 1) y →
      ∃ x : (E.obj (n + 1)).Carrier, AbCocycle E (n + 1) x ∧
        AbCoboundary F n ((F.obj (n + 1)).sub ((φ.f (n + 1)).toFun x) y))

private def forgetRingMod {R : Type} [CommRing R] (M : RingMod R) : AbGroup where
  Carrier := M.Carrier
  zero := M.zero
  add := M.add
  neg := M.neg
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := M.add_zero
  add_left_neg := M.add_left_neg
  add_comm := M.add_comm

private def forgetComplex {R : Type} [CommRing R] (E : Complex R) : AbComplex where
  obj := fun n => forgetRingMod (E.obj n)
  d := fun n => ⟨(E.d n).toFun, (E.d n).map_add⟩
  d_sq := E.d_sq

private def forgetChainMap {R : Type} [CommRing R] {E F : Complex R} (φ : ChainMap E F) :
    AbChainMap (forgetComplex E) (forgetComplex F) where
  f := fun n => ⟨(φ.f n).toFun, (φ.f n).map_add⟩
  comm := φ.comm

private def forgetSemiChainMap {R S : Type} [CommRing R] [CommRing S] {ρ : RingMap R S}
    {E : Complex R} {F : Complex S} (r : SemiChainMap ρ E F) :
    AbChainMap (forgetComplex E) (forgetComplex F) where
  f := fun n => ⟨(r.f n).toFun, (r.f n).map_add⟩
  comm := r.comm

private lemma forgetChainMap_isQuasiIso {R : Type} [CommRing R] {E F : Complex R}
    {φ : ChainMap E F} (h : φ.IsQuasiIso) : (forgetChainMap φ).IsQuasiIso := h

private def cone2Obj (A B C : AbComplex) (n : Int) : AbGroup where
  Carrier := (A.obj n).Carrier × (B.obj n).Carrier × (C.obj (n - 1)).Carrier
  zero := ((A.obj n).zero, (B.obj n).zero, (C.obj (n - 1)).zero)
  add := fun x y =>
    ((A.obj n).add x.1 y.1, (B.obj n).add x.2.1 y.2.1, (C.obj (n - 1)).add x.2.2 y.2.2)
  neg := fun x =>
    ((A.obj n).neg x.1, (B.obj n).neg x.2.1, (C.obj (n - 1)).neg x.2.2)
  add_assoc := fun _ _ _ =>
    Prod.ext ((A.obj n).add_assoc _ _ _)
      (Prod.ext ((B.obj n).add_assoc _ _ _) ((C.obj (n - 1)).add_assoc _ _ _))
  zero_add := fun ⟨x0, x1, x2⟩ =>
    Prod.ext ((A.obj n).zero_add x0)
      (Prod.ext ((B.obj n).zero_add x1) ((C.obj (n - 1)).zero_add x2))
  add_zero := fun ⟨x0, x1, x2⟩ =>
    Prod.ext ((A.obj n).add_zero x0)
      (Prod.ext ((B.obj n).add_zero x1) ((C.obj (n - 1)).add_zero x2))
  add_left_neg := fun _ =>
    Prod.ext ((A.obj n).add_left_neg _)
      (Prod.ext ((B.obj n).add_left_neg _) ((C.obj (n - 1)).add_left_neg _))
  add_comm := fun _ _ =>
    Prod.ext ((A.obj n).add_comm _ _)
      (Prod.ext ((B.obj n).add_comm _ _) ((C.obj (n - 1)).add_comm _ _))

private lemma ab_cast_add (C : AbComplex) {m1 m2 : Int} (h : m1 = m2) (u v : (C.obj m1).Carrier) :
    (h ▸ (C.obj m1).add u v : (C.obj m2).Carrier) = (C.obj m2).add (h ▸ u) (h ▸ v) := by
  subst h; rfl

private lemma ab_cast_sub (C : AbComplex) {m1 m2 : Int} (h : m1 = m2) (u v : (C.obj m1).Carrier) :
    (h ▸ (C.obj m1).sub u v : (C.obj m2).Carrier) = (C.obj m2).sub (h ▸ u) (h ▸ v) := by
  subst h; rfl

private lemma ab_cast_zero (C : AbComplex) {m1 m2 : Int} (h : m1 = m2) :
    (h ▸ (C.obj m1).zero : (C.obj m2).Carrier) = (C.obj m2).zero := by
  subst h; rfl

private lemma ab_cast_d (C : AbComplex) {m1 m2 : Int} (h : m1 = m2) (h1 : m1 + 1 = m2 + 1)
    (u : (C.obj m1).Carrier) :
    (h1 ▸ (C.d m1).toFun u : (C.obj (m2 + 1)).Carrier) = (C.d m2).toFun (h ▸ u) := by
  subst h; rfl

private lemma ab_cast_map {C C' : AbComplex} (φ : AbChainMap C C') {m1 m2 : Int} (h : m1 = m2)
    (u : (C.obj m1).Carrier) :
    (h ▸ (φ.f m1).toFun u : (C'.obj m2).Carrier) = (φ.f m2).toFun (h ▸ u) := by
  subst h; rfl

private def cone2Diff {A B C : AbComplex} (rA : AbChainMap A C) (rB : AbChainMap B C) (n : Int) :
    AbHom (cone2Obj A B C n) (cone2Obj A B C (n + 1)) where
  toFun := fun x =>
    ((A.d n).toFun x.1,
     (B.d n).toFun x.2.1,
     (Int.add_sub_cancel n 1).symm ▸
       (C.obj n).sub
         ((C.obj n).sub ((rB.f n).toFun x.2.1) ((rA.f n).toFun x.1))
         ((Int.sub_add_cancel n 1) ▸ (C.d (n - 1)).toFun x.2.2))
  map_add := fun x y => by
    refine Prod.ext ((A.d n).map_add _ _) (Prod.ext ((B.d n).map_add _ _) ?_)
    dsimp only [cone2Obj]
    rw [(rB.f n).map_add, (rA.f n).map_add, (C.d (n - 1)).map_add,
      ab_cast_add C (Int.sub_add_cancel n 1),
      ab_sub_add_distrib, ab_sub_add_distrib,
      ab_cast_add C (Int.add_sub_cancel n 1).symm]

private def cone2 {A B C : AbComplex} (rA : AbChainMap A C) (rB : AbChainMap B C) : AbComplex where
  obj := cone2Obj A B C
  d := cone2Diff rA rB
  d_sq := fun n x => by
    refine Prod.ext (A.d_sq n x.1) (Prod.ext (B.d_sq n x.2.1) ?_)
    dsimp only [cone2Diff, cone2Obj]
    have hStep : ∀ (m : Int) (hm : m = n) (hm1 : m + 1 = n + 1) (u : (C.obj n).Carrier),
        (hm1 ▸ (C.d m).toFun (hm.symm ▸ u) : (C.obj (n + 1)).Carrier) = (C.d n).toFun u := by
      intro m hm hm1 u; subst hm; rfl
    have hDsq : (C.d n).toFun ((Int.sub_add_cancel n 1) ▸ (C.d (n - 1)).toFun x.2.2) =
        (C.obj (n + 1)).zero := by
      have hG : ∀ (m : Int) (hm : m + 1 = n) (u : (C.obj m).Carrier),
          (C.d n).toFun (hm ▸ (C.d m).toFun u) = (C.obj (n + 1)).zero := by
        intro m hm u; subst hm; exact C.d_sq m u
      exact hG (n - 1) (Int.sub_add_cancel n 1) x.2.2
    rw [hStep (n + 1 - 1) (Int.add_sub_cancel n 1) (Int.sub_add_cancel (n + 1) 1),
      abhom_map_sub, abhom_map_sub, hDsq, ← rB.comm, ← rA.comm,
      ab_sub_zero, ab_sub_self, ab_cast_zero]

private def cone2Mor {A B C A' B' C' : AbComplex}
    {rA : AbChainMap A C} {rB : AbChainMap B C}
    {rA' : AbChainMap A' C'} {rB' : AbChainMap B' C'}
    (mA : AbChainMap A A') (mB : AbChainMap B B') (mC : AbChainMap C C')
    (commA : ∀ n x, (rA'.f n).toFun ((mA.f n).toFun x) = (mC.f n).toFun ((rA.f n).toFun x))
    (commB : ∀ n x, (rB'.f n).toFun ((mB.f n).toFun x) = (mC.f n).toFun ((rB.f n).toFun x)) :
    AbChainMap (cone2 rA rB) (cone2 rA' rB') where
  f := fun n => {
    toFun := fun x => ((mA.f n).toFun x.1, (mB.f n).toFun x.2.1, (mC.f (n - 1)).toFun x.2.2)
    map_add := fun x y =>
      Prod.ext ((mA.f n).map_add _ _)
        (Prod.ext ((mB.f n).map_add _ _) ((mC.f (n - 1)).map_add _ _))
  }
  comm := fun n x => by
    refine Prod.ext (mA.comm n x.1) (Prod.ext (mB.comm n x.2.1) ?_)
    dsimp only [cone2, cone2Diff]
    rw [← ab_cast_map mC (Int.add_sub_cancel n 1).symm,
      abhom_map_sub, abhom_map_sub, commB, commA,
      ← ab_cast_map mC (Int.sub_add_cancel n 1), mC.comm]

private lemma cone2_cocycle_iff {A B C : AbComplex} {rA : AbChainMap A C} {rB : AbChainMap B C}
    {n : Int} (x : ((cone2 rA rB).obj (n + 1)).Carrier) :
    AbCocycle (cone2 rA rB) (n + 1) x ↔
      AbCocycle A (n + 1) x.1 ∧ AbCocycle B (n + 1) x.2.1 ∧
      (C.d n).toFun ((Int.add_sub_cancel n 1) ▸ x.2.2) =
        (C.obj (n + 1)).sub ((rB.f (n + 1)).toFun x.2.1) ((rA.f (n + 1)).toFun x.1) := by
  have hStep : ∀ (m : Int) (hm : m = n) (hm1 : m + 1 = n + 1) (u : (C.obj m).Carrier),
      (hm1 ▸ (C.d m).toFun u : (C.obj (n + 1)).Carrier) = (C.d n).toFun (hm ▸ u) := by
    intro m hm hm1 u; subst hm; rfl
  constructor
  · intro h
    have h1 : (A.d (n + 1)).toFun x.1 = (A.obj (n + 1 + 1)).zero := congrArg Prod.fst h
    have h2 : (B.d (n + 1)).toFun x.2.1 = (B.obj (n + 1 + 1)).zero := congrArg (fun t => t.2.1) h
    have h3 : ((Int.add_sub_cancel (n + 1) 1).symm ▸
        (C.obj (n + 1)).sub
          ((C.obj (n + 1)).sub ((rB.f (n + 1)).toFun x.2.1) ((rA.f (n + 1)).toFun x.1))
          ((Int.sub_add_cancel (n + 1) 1) ▸ (C.d (n + 1 - 1)).toFun x.2.2)) =
        (C.obj (n + 1 + 1 - 1)).zero := congrArg (fun t => t.2.2) h
    have h3' := congrArg (fun t => (Int.add_sub_cancel (n + 1) 1) ▸ t) h3
    rw [eq_cast_symm (α := fun k => (C.obj k).Carrier) (Int.add_sub_cancel (n + 1) 1).symm,
      ab_cast_zero, hStep (n + 1 - 1) (Int.add_sub_cancel n 1) (Int.sub_add_cancel (n + 1) 1)] at h3'
    have h4 := congrArg (fun t => (C.obj (n + 1)).add t ((C.d n).toFun ((Int.add_sub_cancel n 1) ▸ x.2.2))) h3'
    rw [ab_add_sub_cancel, (C.obj (n + 1)).zero_add] at h4
    exact ⟨h1, h2, h4.symm⟩
  · rintro ⟨h1, h2, h3⟩
    refine Prod.ext h1 (Prod.ext h2 ?_)
    dsimp only [cone2, cone2Diff, cone2Obj]
    rw [hStep (n + 1 - 1) (Int.add_sub_cancel n 1) (Int.sub_add_cancel (n + 1) 1),
      h3, ab_sub_self, ab_cast_zero]

private lemma cone2_coboundary_iff {A B C : AbComplex} {rA : AbChainMap A C} {rB : AbChainMap B C}
    {n : Int} (y : ((cone2 rA rB).obj (n + 1)).Carrier) :
    AbCoboundary (cone2 rA rB) n y ↔
      ∃ (a : (A.obj n).Carrier) (b : (B.obj n).Carrier) (c : (C.obj (n - 1)).Carrier),
        (A.d n).toFun a = y.1 ∧ (B.d n).toFun b = y.2.1 ∧
        (C.obj n).sub ((C.obj n).sub ((rB.f n).toFun b) ((rA.f n).toFun a))
          ((Int.sub_add_cancel n 1) ▸ (C.d (n - 1)).toFun c) =
        (Int.add_sub_cancel n 1) ▸ y.2.2 := by
  constructor
  · rintro ⟨⟨a, b, c⟩, hx⟩
    refine ⟨a, b, c, congrArg Prod.fst hx, congrArg (fun t => t.2.1) hx, ?_⟩
    have h3 := congrArg (fun t => (Int.add_sub_cancel n 1) ▸ t.2.2) hx
    dsimp only [cone2, cone2Diff] at h3
    rw [eq_cast_symm (α := fun k => (C.obj k).Carrier) (Int.add_sub_cancel n 1).symm] at h3
    exact h3
  · rintro ⟨a, b, c, h1, h2, h3⟩
    refine ⟨(a, b, c), Prod.ext h1 (Prod.ext h2 ?_)⟩
    dsimp only [cone2, cone2Diff]
    have h3' := congrArg (fun t => (Int.add_sub_cancel n 1).symm ▸ t) h3
    rw [eq_cast_symm (α := fun k => (C.obj k).Carrier) (Int.add_sub_cancel n 1)] at h3'
    exact h3'

private lemma cone2Mor_isQuasiIso {A B C A' B' C' : AbComplex}
    {rA : AbChainMap A C} {rB : AbChainMap B C}
    {rA' : AbChainMap A' C'} {rB' : AbChainMap B' C'}
    (mA : AbChainMap A A') (mB : AbChainMap B B') (mC : AbChainMap C C')
    (commA : ∀ n x, (rA'.f n).toFun ((mA.f n).toFun x) = (mC.f n).toFun ((rA.f n).toFun x))
    (commB : ∀ n x, (rB'.f n).toFun ((mB.f n).toFun x) = (mC.f n).toFun ((rB.f n).toFun x))
    (hA : mA.IsQuasiIso) (hB : mB.IsQuasiIso) (hC : mC.IsQuasiIso) :
    (cone2Mor mA mB mC commA commB).IsQuasiIso := by
  constructor
  · -- Injectivity on H^{n+1}
    intro n x hx hcob
    rw [cone2_cocycle_iff] at hx
    rcases hx with ⟨hx0, hx1, hx2⟩
    rw [cone2_coboundary_iff] at hcob
    rcases hcob with ⟨x0', x1', y', h0', h1', h2'⟩
    dsimp only [cone2Mor] at h0' h1' h2'
    have h0'' : AbCoboundary A' n ((mA.f (n + 1)).toFun x.1) := ⟨x0', h0'⟩
    have h1'' : AbCoboundary B' n ((mB.f (n + 1)).toFun x.2.1) := ⟨x1', h1'⟩
    rcases hA.1 n x.1 hx0 h0'' with ⟨u0, hu0⟩
    rcases hB.1 n x.2.1 hx1 h1'' with ⟨u1, hu1⟩
    let b' : (C.obj n).Carrier :=
      (C.obj n).sub ((Int.add_sub_cancel n 1) ▸ x.2.2)
        ((C.obj n).sub ((rB.f n).toFun u1) ((rA.f n).toFun u0))
    have hb'_cyc : AbCocycle C n b' := by
      change (C.d n).toFun b' = (C.obj (n + 1)).zero
      rw [abhom_map_sub, abhom_map_sub, hx2, rB.comm, rA.comm, hu1, hu0, ab_sub_self]
    let c0 : (A'.obj n).Carrier := (A'.obj n).sub x0' ((mA.f n).toFun u0)
    let c1 : (B'.obj n).Carrier := (B'.obj n).sub x1' ((mB.f n).toFun u1)
    have hc0_cyc : AbCocycle A' n c0 := by
      change (A'.d n).toFun c0 = (A'.obj (n + 1)).zero
      rw [abhom_map_sub, h0', mA.comm, hu0, ab_sub_self]
    have hc1_cyc : AbCocycle B' n c1 := by
      change (B'.d n).toFun c1 = (B'.obj (n + 1)).zero
      rw [abhom_map_sub, h1', mB.comm, hu1, ab_sub_self]
    have hA_surj := hA.2 (n - 1) ((Int.sub_add_cancel n 1).symm ▸ c0)
    have hB_surj := hB.2 (n - 1) ((Int.sub_add_cancel n 1).symm ▸ c1)
    have hc0_cyc' : AbCocycle A' (n - 1 + 1) ((Int.sub_add_cancel n 1).symm ▸ c0) := by
      have hG : ∀ (m : Int) (hm : m = n) (u : (A'.obj n).Carrier),
          AbCocycle A' n u → AbCocycle A' m (hm.symm ▸ u) := by
        intro m hm u hu; subst hm; exact hu
      exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) c0 hc0_cyc
    have hc1_cyc' : AbCocycle B' (n - 1 + 1) ((Int.sub_add_cancel n 1).symm ▸ c1) := by
      have hG : ∀ (m : Int) (hm : m = n) (u : (B'.obj n).Carrier),
          AbCocycle B' n u → AbCocycle B' m (hm.symm ▸ u) := by
        intro m hm u hu; subst hm; exact hu
      exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) c1 hc1_cyc
    rcases hA_surj hc0_cyc' with ⟨v0', hv0'_cyc, w0, hw0⟩
    rcases hB_surj hc1_cyc' with ⟨v1', hv1'_cyc, w1, hw1⟩
    let v0 : (A.obj n).Carrier := (Int.sub_add_cancel n 1) ▸ v0'
    let v1 : (B.obj n).Carrier := (Int.sub_add_cancel n 1) ▸ v1'
    have hv0_cyc : (A.d n).toFun v0 = (A.obj (n + 1)).zero := by
      have hG : ∀ (m : Int) (hm : m = n) (u : (A.obj m).Carrier),
          AbCocycle A m u → (A.d n).toFun (hm ▸ u) = (A.obj (n + 1)).zero := by
        intro m hm u hu; subst hm; exact hu
      exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) v0' hv0'_cyc
    have hv1_cyc : (B.d n).toFun v1 = (B.obj (n + 1)).zero := by
      have hG : ∀ (m : Int) (hm : m = n) (u : (B.obj m).Carrier),
          AbCocycle B m u → (B.d n).toFun (hm ▸ u) = (B.obj (n + 1)).zero := by
        intro m hm u hu; subst hm; exact hu
      exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) v1' hv1'_cyc
    have hw0' : (Int.sub_add_cancel n 1) ▸ (A'.d (n - 1)).toFun w0 =
        (A'.obj n).sub ((mA.f n).toFun v0) c0 := by
      have h := congrArg (fun t => (Int.sub_add_cancel n 1) ▸ t) hw0
      rw [ab_cast_sub A' (Int.sub_add_cancel n 1), ab_cast_map mA (Int.sub_add_cancel n 1),
        eq_cast_symm (α := fun k => (A'.obj k).Carrier) (Int.sub_add_cancel n 1).symm] at h
      exact h
    have hw1' : (Int.sub_add_cancel n 1) ▸ (B'.d (n - 1)).toFun w1 =
        (B'.obj n).sub ((mB.f n).toFun v1) c1 := by
      have h := congrArg (fun t => (Int.sub_add_cancel n 1) ▸ t) hw1
      rw [ab_cast_sub B' (Int.sub_add_cancel n 1), ab_cast_map mB (Int.sub_add_cancel n 1),
        eq_cast_symm (α := fun k => (B'.obj k).Carrier) (Int.sub_add_cancel n 1).symm] at h
      exact h
    -- Now b'' := b' - (rB v1 - rA v0) is a cocycle in C^n whose image under mC is a coboundary
    let b'' : (C.obj n).Carrier :=
      (C.obj n).sub b' ((C.obj n).sub ((rB.f n).toFun v1) ((rA.f n).toFun v0))
    have hb''_cyc : AbCocycle C n b'' := by
      change (C.d n).toFun ((C.obj n).sub b' ((C.obj n).sub ((rB.f n).toFun v1) ((rA.f n).toFun v0))) = (C.obj (n + 1)).zero
      rw [abhom_map_sub, hb'_cyc, abhom_map_sub, rB.comm, rA.comm,
        hv1_cyc, hv0_cyc, abhom_map_zero, abhom_map_zero, ab_sub_self, ab_sub_self]
    have hmc_b' : (mC.f n).toFun b' =
        (C'.obj n).sub ((C'.obj n).sub ((rB'.f n).toFun c1) ((rA'.f n).toFun c0))
          ((Int.sub_add_cancel n 1) ▸ (C'.d (n - 1)).toFun y') := by
      have h2'' : (mC.f n).toFun ((Int.add_sub_cancel n 1) ▸ x.2.2) =
          (C'.obj n).sub ((C'.obj n).sub ((rB'.f n).toFun x1') ((rA'.f n).toFun x0'))
            ((Int.sub_add_cancel n 1) ▸ (C'.d (n - 1)).toFun y') := by
        rw [← ab_cast_map mC (Int.add_sub_cancel n 1)]
        exact h2'.symm
      change (mC.f n).toFun ((C.obj n).sub ((Int.add_sub_cancel n 1) ▸ x.2.2)
        ((C.obj n).sub ((rB.f n).toFun u1) ((rA.f n).toFun u0))) = _
      rw [abhom_map_sub, abhom_map_sub, h2'', ← commB, ← commA,
        abhom_map_sub, abhom_map_sub]
      -- (X - Y - D) - (P - Q) = ((X - P) - (Y - Q)) - D
      let X := (rB'.f n).toFun x1'
      let Y := (rA'.f n).toFun x0'
      let P := (rB'.f n).toFun ((mB.f n).toFun u1)
      let Q := (rA'.f n).toFun ((mA.f n).toFun u0)
      let D := (Int.sub_add_cancel n 1) ▸ (C'.d (n - 1)).toFun y'
      change (C'.obj n).add ((C'.obj n).add ((C'.obj n).add X ((C'.obj n).neg Y)) ((C'.obj n).neg D))
          ((C'.obj n).neg ((C'.obj n).add P ((C'.obj n).neg Q))) =
        (C'.obj n).add ((C'.obj n).add ((C'.obj n).add X ((C'.obj n).neg P))
          ((C'.obj n).neg ((C'.obj n).add Y ((C'.obj n).neg Q)))) ((C'.obj n).neg D)
      rw [ab_neg_add, ab_neg_add, ab_neg_neg]
      rw [(C'.obj n).add_assoc ((C'.obj n).add X ((C'.obj n).neg Y)),
        (C'.obj n).add_comm ((C'.obj n).neg D),
        ← (C'.obj n).add_assoc ((C'.obj n).add X ((C'.obj n).neg Y)),
        ab_add4 (C'.obj n) X ((C'.obj n).neg Y) ((C'.obj n).neg P) Q,
        (C'.obj n).add_comm ((C'.obj n).neg Y) Q]
    have hmc_b'' : AbCoboundary C' (n - 1) ((Int.sub_add_cancel n 1).symm ▸ (mC.f n).toFun b'') := by
      refine ⟨(C'.obj (n - 1)).sub ((C'.obj (n - 1)).sub ((rA'.f (n - 1)).toFun w0) ((rB'.f (n - 1)).toFun w1)) y', ?_⟩
      have hTarget : (Int.sub_add_cancel n 1) ▸ (C'.d (n - 1)).toFun
          ((C'.obj (n - 1)).sub ((C'.obj (n - 1)).sub ((rA'.f (n - 1)).toFun w0) ((rB'.f (n - 1)).toFun w1)) y') =
          (mC.f n).toFun b'' := by
        rw [abhom_map_sub, abhom_map_sub, rA'.comm, rB'.comm,
          ab_cast_sub C' (Int.sub_add_cancel n 1), ab_cast_sub C' (Int.sub_add_cancel n 1),
          ab_cast_map rA' (Int.sub_add_cancel n 1), ab_cast_map rB' (Int.sub_add_cancel n 1),
          hw0', hw1']
        have hRHS : (mC.f n).toFun b'' =
            (C'.obj n).sub
              ((C'.obj n).sub ((C'.obj n).sub ((rB'.f n).toFun c1) ((rA'.f n).toFun c0))
                ((Int.sub_add_cancel n 1) ▸ (C'.d (n - 1)).toFun y'))
              ((C'.obj n).sub ((rB'.f n).toFun ((mB.f n).toFun v1)) ((rA'.f n).toFun ((mA.f n).toFun v0))) := by
          change (mC.f n).toFun ((C.obj n).sub b' ((C.obj n).sub ((rB.f n).toFun v1) ((rA.f n).toFun v0))) = _
          rw [abhom_map_sub, hmc_b']
          congr 1
          rw [abhom_map_sub, ← commB, ← commA]
        rw [hRHS, abhom_map_sub (rA'.f n), abhom_map_sub (rB'.f n)]
        let A1 := (rA'.f n).toFun ((mA.f n).toFun v0)
        let A0 := (rA'.f n).toFun c0
        let B1 := (rB'.f n).toFun ((mB.f n).toFun v1)
        let B0 := (rB'.f n).toFun c1
        let D := (Int.sub_add_cancel n 1) ▸ (C'.d (n - 1)).toFun y'
        change (C'.obj n).add ((C'.obj n).add ((C'.obj n).add A1 ((C'.obj n).neg A0))
            ((C'.obj n).neg ((C'.obj n).add B1 ((C'.obj n).neg B0)))) ((C'.obj n).neg D) =
          (C'.obj n).add ((C'.obj n).add ((C'.obj n).add B0 ((C'.obj n).neg A0)) ((C'.obj n).neg D))
            ((C'.obj n).neg ((C'.obj n).add B1 ((C'.obj n).neg A1)))
        rw [ab_neg_add, ab_neg_add, ab_neg_neg]
        rw [(C'.obj n).add_assoc ((C'.obj n).add B0 ((C'.obj n).neg A0)),
          (C'.obj n).add_comm ((C'.obj n).neg D),
          ← (C'.obj n).add_assoc ((C'.obj n).add B0 ((C'.obj n).neg A0))]
        congr 1
        rw [ab_add4 (C'.obj n) A1 ((C'.obj n).neg A0) ((C'.obj n).neg B1) B0,
          ab_neg_neg,
          (C'.obj n).add_comm A1 ((C'.obj n).neg B1),
          (C'.obj n).add_comm ((C'.obj n).neg A0) B0,
          (C'.obj n).add_comm ((C'.obj n).add ((C'.obj n).neg B1) A1)]
      have hT := congrArg (fun t => (Int.sub_add_cancel n 1).symm ▸ t) hTarget
      rw [eq_cast_symm (α := fun k => (C'.obj k).Carrier) (Int.sub_add_cancel n 1)] at hT
      exact hT
    have hb''_cyc' : AbCocycle C (n - 1 + 1) ((Int.sub_add_cancel n 1).symm ▸ b'') := by
      have hG : ∀ (m : Int) (hm : m = n) (u : (C.obj n).Carrier),
          AbCocycle C n u → AbCocycle C m (hm.symm ▸ u) := by
        intro m hm u hu; subst hm; exact hu
      exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) b'' hb''_cyc
    have hmc_b''_eq : (mC.f (n - 1 + 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ b'') =
        (Int.sub_add_cancel n 1).symm ▸ (mC.f n).toFun b'' :=
      (ab_cast_map mC (Int.sub_add_cancel n 1).symm b'').symm
    rw [← hmc_b''_eq] at hmc_b''
    rcases hC.1 (n - 1) ((Int.sub_add_cancel n 1).symm ▸ b'') hb''_cyc' hmc_b'' with ⟨z, hz⟩
    have hz' : (Int.sub_add_cancel n 1) ▸ (C.d (n - 1)).toFun z = b'' := by
      have h := congrArg (fun t => (Int.sub_add_cancel n 1) ▸ t) hz
      rw [eq_cast_symm (α := fun k => (C.obj k).Carrier) (Int.sub_add_cancel n 1).symm] at h
      exact h
    rw [cone2_coboundary_iff]
    refine ⟨(A.obj n).add u0 v0, (B.obj n).add u1 v1, (C.obj (n - 1)).neg z, ?_, ?_, ?_⟩
    · rw [(A.d n).map_add, hu0, hv0_cyc, (A.obj (n + 1)).add_zero]
    · rw [(B.d n).map_add, hu1, hv1_cyc, (B.obj (n + 1)).add_zero]
    · rw [(rB.f n).map_add, (rA.f n).map_add, abhom_map_neg,
        ab_sub_add_distrib,
        show ((Int.sub_add_cancel n 1) ▸ (C.obj (n - 1 + 1)).neg ((C.d (n - 1)).toFun z) : (C.obj n).Carrier) =
          (C.obj n).neg ((Int.sub_add_cancel n 1) ▸ (C.d (n - 1)).toFun z) by
            have hG : ∀ (m : Int) (hm : m = n) (u : (C.obj m).Carrier),
                (hm ▸ (C.obj m).neg u : (C.obj n).Carrier) = (C.obj n).neg (hm ▸ u) := by
              intro m hm u; subst hm; rfl
            exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) ((C.d (n - 1)).toFun z),
        hz']
      -- (R + S) - (X - R - S) = X
      let R := (C.obj n).sub ((rB.f n).toFun u1) ((rA.f n).toFun u0)
      let S := (C.obj n).sub ((rB.f n).toFun v1) ((rA.f n).toFun v0)
      let X := (Int.add_sub_cancel n 1) ▸ x.2.2
      change (C.obj n).add ((C.obj n).add R S)
          ((C.obj n).neg ((C.obj n).neg ((C.obj n).sub ((C.obj n).sub X R) S))) = X
      rw [ab_neg_neg, (C.obj n).add_comm R S, (C.obj n).add_comm ((C.obj n).add S R),
        ← (C.obj n).add_assoc, ab_add_sub_cancel, ab_add_sub_cancel]
  · -- Surjectivity on H^{n+1}
    intro n y hy
    rw [cone2_cocycle_iff] at hy
    rcases hy with ⟨hy0, hy1, hy2⟩
    rcases hA.2 n y.1 hy0 with ⟨x0, hx0_cyc, w0, hw0⟩
    rcases hB.2 n y.2.1 hy1 with ⟨x1, hx1_cyc, w1, hw1⟩
    let p : (C.obj (n + 1)).Carrier := (C.obj (n + 1)).sub ((rB.f (n + 1)).toFun x1) ((rA.f (n + 1)).toFun x0)
    have hp_cyc : AbCocycle C (n + 1) p := by
      change (C.d (n + 1)).toFun p = (C.obj (n + 1 + 1)).zero
      rw [abhom_map_sub, rB.comm, rA.comm, hx1_cyc, hx0_cyc,
        abhom_map_zero, abhom_map_zero, ab_sub_self]
    have hmp_cob : AbCoboundary C' n ((mC.f (n + 1)).toFun p) := by
      refine ⟨(C'.obj n).add ((Int.add_sub_cancel n 1) ▸ y.2.2)
          ((C'.obj n).sub ((rB'.f n).toFun w1) ((rA'.f n).toFun w0)), ?_⟩
      rw [(C'.d n).map_add, abhom_map_sub, hy2, rB'.comm, rA'.comm, hw1, hw0]
      have hRHS : (mC.f (n + 1)).toFun p =
          (C'.obj (n + 1)).sub ((rB'.f (n + 1)).toFun ((mB.f (n + 1)).toFun x1))
            ((rA'.f (n + 1)).toFun ((mA.f (n + 1)).toFun x0)) := by
        change (mC.f (n + 1)).toFun ((C.obj (n + 1)).sub ((rB.f (n + 1)).toFun x1) ((rA.f (n + 1)).toFun x0)) = _
        rw [abhom_map_sub, ← commB, ← commA]
      rw [hRHS, abhom_map_sub, abhom_map_sub]
      let Y1 := (rB'.f (n + 1)).toFun y.2.1
      let Y0 := (rA'.f (n + 1)).toFun y.1
      let X1 := (rB'.f (n + 1)).toFun ((mB.f (n + 1)).toFun x1)
      let X0 := (rA'.f (n + 1)).toFun ((mA.f (n + 1)).toFun x0)
      change (C'.obj (n + 1)).add ((C'.obj (n + 1)).add Y1 ((C'.obj (n + 1)).neg Y0))
          ((C'.obj (n + 1)).add ((C'.obj (n + 1)).add X1 ((C'.obj (n + 1)).neg Y1))
            ((C'.obj (n + 1)).neg ((C'.obj (n + 1)).add X0 ((C'.obj (n + 1)).neg Y0)))) =
        (C'.obj (n + 1)).add X1 ((C'.obj (n + 1)).neg X0)
      rw [ab_neg_add, ab_neg_neg,
        ab_add4 (C'.obj (n + 1)) X1 ((C'.obj (n + 1)).neg Y1) ((C'.obj (n + 1)).neg X0) Y0,
        (C'.obj (n + 1)).add_comm ((C'.obj (n + 1)).add X1 ((C'.obj (n + 1)).neg X0)),
        ← (C'.obj (n + 1)).add_assoc,
        ab_add4 (C'.obj (n + 1)) Y1 ((C'.obj (n + 1)).neg Y0) ((C'.obj (n + 1)).neg Y1) Y0,
        ab_add_right_neg, (C'.obj (n + 1)).add_left_neg, (C'.obj (n + 1)).zero_add,
        (C'.obj (n + 1)).zero_add]
    rcases hC.1 n p hp_cyc hmp_cob with ⟨b0, hb0⟩
    let q : (C'.obj n).Carrier :=
      (C'.obj n).sub ((C'.obj n).sub ((mC.f n).toFun b0) ((Int.add_sub_cancel n 1) ▸ y.2.2))
        ((C'.obj n).sub ((rB'.f n).toFun w1) ((rA'.f n).toFun w0))
    have hq_cyc : AbCocycle C' n q := by
      change (C'.d n).toFun q = (C'.obj (n + 1)).zero
      rw [abhom_map_sub, abhom_map_sub, abhom_map_sub, mC.comm, hb0, hy2, rB'.comm, rA'.comm,
        hw1, hw0]
      change (C'.obj (n + 1)).sub ((C'.obj (n + 1)).sub
          ((mC.f (n + 1)).toFun ((C.obj (n + 1)).sub ((rB.f (n + 1)).toFun x1) ((rA.f (n + 1)).toFun x0)))
          ((C'.obj (n + 1)).sub ((rB'.f (n + 1)).toFun y.2.1) ((rA'.f (n + 1)).toFun y.1)))
        ((C'.obj (n + 1)).sub
          ((rB'.f (n + 1)).toFun ((B'.obj (n + 1)).sub ((mB.f (n + 1)).toFun x1) y.2.1))
          ((rA'.f (n + 1)).toFun ((A'.obj (n + 1)).sub ((mA.f (n + 1)).toFun x0) y.1))) =
        (C'.obj (n + 1)).zero
      rw [abhom_map_sub, ← commB, ← commA, abhom_map_sub, abhom_map_sub]
      let Y1 := (rB'.f (n + 1)).toFun y.2.1
      let Y0 := (rA'.f (n + 1)).toFun y.1
      let X1 := (rB'.f (n + 1)).toFun ((mB.f (n + 1)).toFun x1)
      let X0 := (rA'.f (n + 1)).toFun ((mA.f (n + 1)).toFun x0)
      have hEq : (C'.obj (n + 1)).sub ((C'.obj (n + 1)).sub X1 X0) ((C'.obj (n + 1)).sub Y1 Y0) =
          (C'.obj (n + 1)).sub ((C'.obj (n + 1)).sub X1 Y1) ((C'.obj (n + 1)).sub X0 Y0) := by
        change (C'.obj (n + 1)).add ((C'.obj (n + 1)).add X1 ((C'.obj (n + 1)).neg X0))
            ((C'.obj (n + 1)).neg ((C'.obj (n + 1)).add Y1 ((C'.obj (n + 1)).neg Y0))) =
          (C'.obj (n + 1)).add ((C'.obj (n + 1)).add X1 ((C'.obj (n + 1)).neg Y1))
            ((C'.obj (n + 1)).neg ((C'.obj (n + 1)).add X0 ((C'.obj (n + 1)).neg Y0)))
        rw [ab_neg_add, ab_neg_add, ab_neg_neg,
          ab_add4 (C'.obj (n + 1)) X1 ((C'.obj (n + 1)).neg X0) ((C'.obj (n + 1)).neg Y1) Y0,
          ab_add4 (C'.obj (n + 1)) X1 ((C'.obj (n + 1)).neg Y1) ((C'.obj (n + 1)).neg X0) Y0]
      rw [hEq, ab_sub_self]
    have hq_cyc' : AbCocycle C' (n - 1 + 1) ((Int.sub_add_cancel n 1).symm ▸ q) := by
      have hG : ∀ (m : Int) (hm : m = n) (u : (C'.obj n).Carrier),
          AbCocycle C' n u → AbCocycle C' m (hm.symm ▸ u) := by
        intro m hm u hu; subst hm; exact hu
      exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) q hq_cyc
    rcases hC.2 (n - 1) ((Int.sub_add_cancel n 1).symm ▸ q) hq_cyc' with ⟨c', hc'_cyc, v, hv⟩
    let c : (C.obj n).Carrier := (Int.sub_add_cancel n 1) ▸ c'
    have hc_cyc : (C.d n).toFun c = (C.obj (n + 1)).zero := by
      have hG : ∀ (m : Int) (hm : m = n) (u : (C.obj m).Carrier),
          AbCocycle C m u → (C.d n).toFun (hm ▸ u) = (C.obj (n + 1)).zero := by
        intro m hm u hu; subst hm; exact hu
      exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) c' hc'_cyc
    have hv' : (Int.sub_add_cancel n 1) ▸ (C'.d (n - 1)).toFun v =
        (C'.obj n).sub ((mC.f n).toFun c) q := by
      have h := congrArg (fun t => (Int.sub_add_cancel n 1) ▸ t) hv
      rw [ab_cast_sub C' (Int.sub_add_cancel n 1), ab_cast_map mC (Int.sub_add_cancel n 1),
        eq_cast_symm (α := fun k => (C'.obj k).Carrier) (Int.sub_add_cancel n 1).symm] at h
      exact h
    refine ⟨(x0, x1, (Int.add_sub_cancel n 1).symm ▸ (C.obj n).sub b0 c), ?_, ?_⟩
    · refine (cone2_cocycle_iff (rA := rA) (rB := rB)
          (x := (x0, x1, (Int.add_sub_cancel n 1).symm ▸ (C.obj n).sub b0 c))).mpr
        ⟨hx0_cyc, hx1_cyc, ?_⟩
      dsimp only
      rw [eq_cast_symm (α := fun k => (C.obj k).Carrier) (Int.add_sub_cancel n 1).symm,
        abhom_map_sub, hb0, hc_cyc, ab_sub_zero]
    · rw [cone2_coboundary_iff]
      refine ⟨w0, w1, v, hw0, hw1, ?_⟩
      change _ = (Int.add_sub_cancel n 1) ▸
        (C'.obj (n + 1 - 1)).sub
          ((mC.f (n + 1 - 1)).toFun ((Int.add_sub_cancel n 1).symm ▸ (C.obj n).sub b0 c)) y.2.2
      rw [ab_cast_sub C' (Int.add_sub_cancel n 1),
        ab_cast_map mC (Int.add_sub_cancel n 1),
        eq_cast_symm (α := fun k => (C.obj k).Carrier) (Int.add_sub_cancel n 1).symm,
        abhom_map_sub, hv']
      let M0 := (mC.f n).toFun b0
      let Y2 := (Int.add_sub_cancel n 1) ▸ y.2.2
      let W := (C'.obj n).sub ((rB'.f n).toFun w1) ((rA'.f n).toFun w0)
      let MC := (mC.f n).toFun c
      change (C'.obj n).sub W ((C'.obj n).sub MC ((C'.obj n).sub ((C'.obj n).sub M0 Y2) W)) =
        (C'.obj n).sub ((C'.obj n).sub M0 MC) Y2
      change (C'.obj n).add W ((C'.obj n).neg ((C'.obj n).add MC
          ((C'.obj n).neg ((C'.obj n).add ((C'.obj n).add M0 ((C'.obj n).neg Y2)) ((C'.obj n).neg W))))) =
        (C'.obj n).add ((C'.obj n).add M0 ((C'.obj n).neg MC)) ((C'.obj n).neg Y2)
      rw [ab_neg_add, ab_neg_neg, (C'.obj n).add_comm ((C'.obj n).neg MC),
        ← (C'.obj n).add_assoc W, (C'.obj n).add_comm W,
        (C'.obj n).add_assoc ((C'.obj n).add M0 ((C'.obj n).neg Y2)),
        (C'.obj n).add_left_neg, (C'.obj n).add_zero,
        (C'.obj n).add_assoc, (C'.obj n).add_comm ((C'.obj n).neg Y2),
        ← (C'.obj n).add_assoc]

/-- Bridge: `forgetComplex (cech2 E)` is definitionally equal to `cone2 (forgetSemiChainMap E.r0) (forgetSemiChainMap E.r1)`. -/
private lemma cech2Mor_isQuasiIso {k : Type} [Field k] {X : RingedCover2 k}
    {E F : Cover2Complex X} {s : Cover2Mor E F} (hs : s.IsQuasiIso) :
    (cech2Mor s).IsQuasiIso := by
  exact cone2Mor_isQuasiIso
    (rA := forgetSemiChainMap E.r0) (rB := forgetSemiChainMap E.r1)
    (rA' := forgetSemiChainMap F.r0) (rB' := forgetSemiChainMap F.r1)
    (forgetChainMap s.m0) (forgetChainMap s.m1) (forgetChainMap s.m01)
    (fun n x => s.comm0 n x) (fun n x => s.comm1 n x) hs.1 hs.2.1 hs.2.2

/-- A `Cover2Homotopy` induces a `ChainHomotopy` on `cech2`. -/
private def cech2Homotopy {k : Type} [Field k] {X : RingedCover2 k}
    {E F : Cover2Complex X} {φ ψ : Cover2Mor E F} (H : Cover2Homotopy φ ψ) :
    ChainHomotopy (cech2Mor φ) (cech2Mor ψ) where
  h := fun n => {
    toFun := fun a =>
      ((H.h0.h n).toFun a.1,
       (H.h1.h n).toFun a.2.1,
       (F.U01.obj (n - 1)).neg ((H.h01.h (n - 1)).toFun
         ((Int.sub_add_cancel n 1).symm ▸ ((Int.add_sub_cancel n 1) ▸ a.2.2))))
    map_add := fun a b => by
      refine Prod.ext ((H.h0.h n).map_add _ _) (Prod.ext ((H.h1.h n).map_add _ _) ?_)
      dsimp only [cech2, cech2Mod]
      rw [eq_cast_add E.U01 (Int.add_sub_cancel n 1),
        eq_cast_add E.U01 (Int.sub_add_cancel n 1).symm,
        (H.h01.h (n - 1)).map_add, rm_neg_add]
    map_smul := fun c a => by
      refine Prod.ext ((H.h0.h n).map_smul _ _) (Prod.ext ((H.h1.h n).map_smul _ _) ?_)
      dsimp only [cech2, cech2Mod]
      rw [eq_cast_smul E.U01 (Int.add_sub_cancel n 1),
        eq_cast_smul E.U01 (Int.sub_add_cancel n 1).symm,
        (H.h01.h (n - 1)).map_smul, rm_smul_neg]
  }
  homotopy := fun n a => by
    refine Prod.ext (H.h0.homotopy n a.1) (Prod.ext (H.h1.homotopy n a.2.1) ?_)
    dsimp only [cech2, cech2Mod, cech2Diff, cech2Mor]
    let b : (E.U01.obj n).Carrier := (Int.add_sub_cancel n 1) ▸ a.2.2
    have hcast_b : (Int.sub_add_cancel n 1).symm ▸ ((Int.add_sub_cancel n 1) ▸ a.2.2) =
        (Int.sub_add_cancel n 1).symm ▸ b := rfl
    have hD_neg : (Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun
        ((F.U01.obj (n - 1)).neg ((H.h01.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ b))) =
        (F.U01.obj n).neg ((Int.sub_add_cancel n 1) ▸
          (F.U01.d (n - 1)).toFun ((H.h01.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ b))) := by
      rw [rlin_map_neg, eq_cast_neg F.U01 (Int.sub_add_cancel n 1)]
    have hStep2 : (Int.sub_add_cancel (n + 1) 1).symm ▸ ((Int.add_sub_cancel (n + 1) 1) ▸
        ((Int.add_sub_cancel (n + 1) 1).symm ▸
          (E.U01.obj (n + 1)).sub
            ((E.U01.obj (n + 1)).sub ((E.r1.f (n + 1)).toFun a.2.1) ((E.r0.f (n + 1)).toFun a.1))
            ((Int.sub_add_cancel (n + 1) 1) ▸ (E.U01.d (n + 1 - 1)).toFun a.2.2))) =
        (Int.sub_add_cancel (n + 1) 1).symm ▸
          (E.U01.obj (n + 1)).sub
            ((E.U01.obj (n + 1)).sub ((E.r1.f (n + 1)).toFun a.2.1) ((E.r0.f (n + 1)).toFun a.1))
            ((E.U01.d n).toFun b) := by
      rw [eq_cast_symm (α := fun k => (E.U01.obj k).Carrier) (Int.add_sub_cancel (n + 1) 1).symm]
      have hD : (Int.sub_add_cancel (n + 1) 1) ▸ (E.U01.d (n + 1 - 1)).toFun a.2.2 =
          (E.U01.d n).toFun b := by
        exact eq_cast_d E.U01 (Int.add_sub_cancel n 1) (Int.sub_add_cancel (n + 1) 1) a.2.2
      rw [hD]
    have hH01_shift : (H.h01.h (n + 1 - 1)).toFun ((Int.sub_add_cancel (n + 1) 1).symm ▸
        (E.U01.obj (n + 1)).sub
          ((E.U01.obj (n + 1)).sub ((E.r1.f (n + 1)).toFun a.2.1) ((E.r0.f (n + 1)).toFun a.1))
          ((E.U01.d n).toFun b)) =
        (Int.add_sub_cancel n 1).symm ▸ (H.h01.h n).toFun
          ((E.U01.obj (n + 1)).sub
            ((E.U01.obj (n + 1)).sub ((E.r1.f (n + 1)).toFun a.2.1) ((E.r0.f (n + 1)).toFun a.1))
            ((E.U01.d n).toFun b)) := by
      have hG : ∀ (m : Int) (hm : n = m) (hm1 : n + 1 = m + 1) (u : (E.U01.obj (n + 1)).Carrier),
          (H.h01.h m).toFun (hm1 ▸ u) = hm ▸ (H.h01.h n).toFun u := by
        intro m hm hm1 u; subst hm; rfl
      exact hG (n + 1 - 1) (Int.add_sub_cancel n 1).symm (Int.sub_add_cancel (n + 1) 1).symm _
    have hHom_b : (F.U01.obj n).sub ((φ.m01.f n).toFun b) ((ψ.m01.f n).toFun b) =
        (F.U01.obj n).add
          ((Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun ((H.h01.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ b)))
          ((H.h01.h n).toFun ((E.U01.d n).toFun b)) := by
      have h := congrArg (fun t => (Int.sub_add_cancel n 1) ▸ t)
        (H.h01.homotopy (n - 1) ((Int.sub_add_cancel n 1).symm ▸ b))
      rw [eq_cast_sub F.U01 (Int.sub_add_cancel n 1),
        eq_cast_chainmap φ.m01 (Int.sub_add_cancel n 1),
        eq_cast_chainmap ψ.m01 (Int.sub_add_cancel n 1),
        eq_cast_symm (α := fun k => (E.U01.obj k).Carrier) (Int.sub_add_cancel n 1).symm,
        eq_cast_add F.U01 (Int.sub_add_cancel n 1)] at h
      rw [h]
      congr 1
      have hG : ∀ (m : Int) (hm : m = n) (hm1 : m + 1 = n + 1) (u : (E.U01.obj n).Carrier),
          (hm ▸ (H.h01.h m).toFun ((E.U01.d m).toFun (hm.symm ▸ u)) : (F.U01.obj n).Carrier) =
            (H.h01.h n).toFun ((E.U01.d n).toFun u) := by
        intro m hm hm1 u; subst hm; rfl
      exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) (congrArg (· + 1) (Int.sub_add_cancel n 1)) b
    -- Apply transport (Int.add_sub_cancel n 1) to both sides
    have hGoal : (F.U01.obj n).sub ((φ.m01.f n).toFun b) ((ψ.m01.f n).toFun b) =
        (F.U01.obj n).add
          ((F.U01.obj n).sub
            ((F.U01.obj n).sub ((F.r1.f n).toFun ((H.h1.h n).toFun a.2.1))
              ((F.r0.f n).toFun ((H.h0.h n).toFun a.1)))
            ((Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun
              ((F.U01.obj (n - 1)).neg ((H.h01.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ b)))))
          ((F.U01.obj n).neg ((H.h01.h n).toFun
            ((E.U01.obj (n + 1)).sub
              ((E.U01.obj (n + 1)).sub ((E.r1.f (n + 1)).toFun a.2.1) ((E.r0.f (n + 1)).toFun a.1))
              ((E.U01.d n).toFun b)))) := by
      rw [hD_neg, H.comm1, H.comm0, rlin_map_sub, rlin_map_sub, hHom_b]
      let R := (F.U01.obj n).sub ((H.h01.h n).toFun ((E.r1.f (n + 1)).toFun a.2.1))
        ((H.h01.h n).toFun ((E.r0.f (n + 1)).toFun a.1))
      let D1 := (Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun ((H.h01.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ b))
      let D2 := (H.h01.h n).toFun ((E.U01.d n).toFun b)
      change (F.U01.obj n).add D1 D2 =
        (F.U01.obj n).add ((F.U01.obj n).add R ((F.U01.obj n).neg ((F.U01.obj n).neg D1)))
          ((F.U01.obj n).neg ((F.U01.obj n).add R ((F.U01.obj n).neg D2)))
      rw [rm_neg_neg, rm_neg_add, rm_neg_neg,
        rm_add4 (F.U01.obj n) R D1 ((F.U01.obj n).neg R) D2,
        rm_add_right_neg, (F.U01.obj n).zero_add]
    have hGoal' := congrArg (fun t => (Int.add_sub_cancel n 1).symm ▸ t) hGoal
    rw [eq_cast_sub F.U01 (Int.add_sub_cancel n 1).symm,
      eq_cast_chainmap φ.m01 (Int.add_sub_cancel n 1).symm,
      eq_cast_chainmap ψ.m01 (Int.add_sub_cancel n 1).symm,
      eq_cast_symm (α := fun k => (E.U01.obj k).Carrier) (Int.add_sub_cancel n 1),
      eq_cast_add F.U01 (Int.add_sub_cancel n 1).symm,
      eq_cast_neg F.U01 (Int.add_sub_cancel n 1).symm] at hGoal'
    rw [hStep2, hH01_shift, hcast_b]
    exact hGoal'

/-- `DerivedEq2 φ ψ` implies `cech2Mor φ` and `cech2Mor ψ` induce the same map on `H*(cech2)`. -/
private lemma derivedEq2_cohom {k : Type} [Field k] {X : RingedCover2 k}
    {E F : Cover2Complex X} {φ ψ : Cover2Mor E F} (h : DerivedEq2 φ ψ) :
    ∀ (n : Int) (x : ((cech2 E).obj (n + 1)).Carrier),
      IsCocycle (cech2 E) (n + 1) x →
      IsCoboundary (cech2 F) n
        (((cech2 F).obj (n + 1)).sub (((cech2Mor φ).f (n + 1)).toFun x) (((cech2Mor ψ).f (n + 1)).toFun x)) := by
  induction h with
  | @of_homotopy E' F' φ' ψ' hH =>
    rcases hH with ⟨H⟩
    intro n x hx
    let Hc := cech2Homotopy H
    refine ⟨(Hc.h n).toFun x, ?_⟩
    have h1 := Hc.homotopy n x
    rw [hx, rlin_map_zero, ((cech2 F').obj (n + 1)).add_zero] at h1
    exact h1.symm
  | @refl E' F' φ' =>
    intro n x _
    refine ⟨((cech2 F').obj n).zero, ?_⟩
    rw [rlin_map_zero, rm_sub_self]
  | @symm E' F' φ' ψ' _ ih =>
    intro n x hx
    rcases ih n x hx with ⟨w, hw⟩
    refine ⟨((cech2 F').obj n).neg w, ?_⟩
    rw [rlin_map_neg, hw, rm_neg_sub]
  | @trans E' F' φ' ψ' χ' _ _ ih1 ih2 =>
    intro n x hx
    rcases ih1 n x hx with ⟨w1, hw1⟩
    rcases ih2 n x hx with ⟨w2, hw2⟩
    refine ⟨((cech2 F').obj n).add w1 w2, ?_⟩
    rw [((cech2 F').d n).map_add, hw1, hw2, rm_sub_add_sub]
  | @cancel_left E' F' G' s φ' ψ' hs _ ih =>
    intro n x hx
    have hqi := cech2Mor_isQuasiIso hs
    let diff := ((cech2 F').obj (n + 1)).sub (((cech2Mor φ').f (n + 1)).toFun x)
      (((cech2Mor ψ').f (n + 1)).toFun x)
    have hdiff_cyc : IsCocycle (cech2 F') (n + 1) diff := by
      change ((cech2 F').d (n + 1)).toFun diff = ((cech2 F').obj (n + 1 + 1)).zero
      rw [rlin_map_sub, (cech2Mor φ').comm, (cech2Mor ψ').comm, hx,
        rlin_map_zero, rlin_map_zero, rm_sub_self]
    have hs_diff : IsCoboundary (cech2 G') n (((cech2Mor s).f (n + 1)).toFun diff) := by
      change IsCoboundary (cech2 G') n (((cech2Mor s).f (n + 1)).toFun
        (((cech2 F').obj (n + 1)).sub (((cech2Mor φ').f (n + 1)).toFun x) (((cech2Mor ψ').f (n + 1)).toFun x)))
      rw [rlin_map_sub]
      exact ih n x hx
    exact hqi.1 n diff hdiff_cyc hs_diff
  | @cancel_right D' E' F' t φ' ψ' ht _ ih =>
    intro n x hx
    have hqi := cech2Mor_isQuasiIso ht
    rcases hqi.2 n x hx with ⟨u, hu_cyc, w, hw⟩
    rcases ih n u hu_cyc with ⟨v, hv⟩
    let M := (cech2 F').obj (n + 1)
    refine ⟨((cech2 F').obj n).sub v
      (((cech2 F').obj n).sub (((cech2Mor φ').f n).toFun w) (((cech2Mor ψ').f n).toFun w)), ?_⟩
    rw [rlin_map_sub, rlin_map_sub, hv, (cech2Mor φ').comm, (cech2Mor ψ').comm, hw,
      rlin_map_sub, rlin_map_sub]
    let P1 := ((cech2Mor φ').f (n + 1)).toFun (((cech2Mor t).f (n + 1)).toFun u)
    let Q1 := ((cech2Mor ψ').f (n + 1)).toFun (((cech2Mor t).f (n + 1)).toFun u)
    let P2 := ((cech2Mor φ').f (n + 1)).toFun x
    let Q2 := ((cech2Mor ψ').f (n + 1)).toFun x
    change M.sub (M.sub P1 Q1) (M.sub (M.sub P1 P2) (M.sub Q1 Q2)) = M.sub P2 Q2
    change M.add (M.add P1 (M.neg Q1))
      (M.neg (M.add (M.add P1 (M.neg P2)) (M.neg (M.add Q1 (M.neg Q2))))) = M.add P2 (M.neg Q2)
    rw [rm_neg_add, rm_neg_neg, rm_neg_add, rm_neg_neg,
      rm_add4 M (M.neg P1) P2 Q1 (M.neg Q2),
      ← M.add_assoc,
      rm_add4 M P1 (M.neg Q1) (M.neg P1) Q1,
      rm_add_right_neg, M.add_left_neg, M.zero_add, M.zero_add]

/-! ## Section 3: Direct Proofs of Parts (1b), (2a), and (3a) -/

/-- Proof of (1b): vanishing overlap homotopy obstructions yield a global Čech chain homotopy. -/
private theorem proof_1b {k : Type} [Field k] (X : RingedCover2 k) (E F : Cover2Complex X)
    (φ ψ : Cover2Mor E F)
    (h0 : ChainHomotopy φ.m0 ψ.m0) (h1 : ChainHomotopy φ.m1 ψ.m1)
    (h01 : ChainHomotopy φ.m01 ψ.m01)
    (hγ0 : ∃ (γ0 : SemiShiftMap X.res0 E.U0 F.U01),
      (∀ n x, (γ0.h n).toFun x =
        (F.U01.obj n).sub ((F.r0.f n).toFun ((h0.h n).toFun x))
          ((h01.h n).toFun ((E.r0.f (n + 1)).toFun x))) ∧
      γ0.IsNullHomotopic)
    (hγ1 : ∃ (γ1 : SemiShiftMap X.res1 E.U1 F.U01),
      (∀ n x, (γ1.h n).toFun x =
        (F.U01.obj n).sub ((F.r1.f n).toFun ((h1.h n).toFun x))
          ((h01.h n).toFun ((E.r1.f (n + 1)).toFun x))) ∧
      γ1.IsNullHomotopic) :
    Nonempty (ChainHomotopy (cech2Mor φ) (cech2Mor ψ)) := by
  rcases hγ0 with ⟨γ0, hγ0_eq, s0, hs0⟩
  rcases hγ1 with ⟨γ1, hγ1_eq, s1, hs1⟩
  have heq2 : ∀ m : Int, m - 1 + 1 + 1 = m + 1 := fun m => by omega
  refine ⟨{
    h := fun n => {
      toFun := fun a =>
        ((h0.h n).toFun a.1,
         (h1.h n).toFun a.2.1,
         (F.U01.obj (n - 1)).add
           ((F.U01.obj (n - 1)).neg ((h01.h (n - 1)).toFun
             ((Int.sub_add_cancel n 1).symm ▸ ((Int.add_sub_cancel n 1) ▸ a.2.2))))
           ((F.U01.obj (n - 1)).sub
             ((s1 (n - 1)).toFun ((heq2 n).symm ▸ a.2.1))
             ((s0 (n - 1)).toFun ((heq2 n).symm ▸ a.1))))
      map_add := fun a b => by
        refine Prod.ext ((h0.h n).map_add _ _) (Prod.ext ((h1.h n).map_add _ _) ?_)
        dsimp only [cech2, cech2Mod]
        rw [eq_cast_add E.U01 (Int.add_sub_cancel n 1),
          eq_cast_add E.U01 (Int.sub_add_cancel n 1).symm,
          (h01.h (n - 1)).map_add, rm_neg_add,
          eq_cast_add E.U1 (heq2 n).symm, eq_cast_add E.U0 (heq2 n).symm,
          (s1 (n - 1)).map_add, (s0 (n - 1)).map_add,
          rm_sub_add_distrib, rm_add4]
      map_smul := fun c a => by
        refine Prod.ext ((h0.h n).map_smul _ _) (Prod.ext ((h1.h n).map_smul _ _) ?_)
        dsimp only [cech2, cech2Mod]
        rw [eq_cast_smul E.U01 (Int.add_sub_cancel n 1),
          eq_cast_smul E.U01 (Int.sub_add_cancel n 1).symm,
          (h01.h (n - 1)).map_smul, ← rm_smul_neg,
          eq_cast_smul E.U1 (heq2 n).symm, eq_cast_smul E.U0 (heq2 n).symm,
          (s1 (n - 1)).map_smul, (s0 (n - 1)).map_smul,
          X.alg_res1, X.alg_res0, ← rm_smul_sub, ← (F.U01.obj (n - 1)).smul_add]
    }
    homotopy := fun n a => by
      refine Prod.ext (h0.homotopy n a.1) (Prod.ext (h1.homotopy n a.2.1) ?_)
      dsimp only [cech2, cech2Mod, cech2Diff, cech2Mor]
      let b : (E.U01.obj n).Carrier := (Int.add_sub_cancel n 1) ▸ a.2.2
      have hHom_b : (F.U01.obj n).sub ((φ.m01.f n).toFun b) ((ψ.m01.f n).toFun b) =
          (F.U01.obj n).add
            ((Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun
              ((h01.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ b)))
            ((h01.h n).toFun ((E.U01.d n).toFun b)) := by
        have h := congrArg (fun t => (Int.sub_add_cancel n 1) ▸ t)
          (h01.homotopy (n - 1) ((Int.sub_add_cancel n 1).symm ▸ b))
        rw [eq_cast_sub F.U01 (Int.sub_add_cancel n 1),
          eq_cast_chainmap φ.m01 (Int.sub_add_cancel n 1),
          eq_cast_chainmap ψ.m01 (Int.sub_add_cancel n 1),
          eq_cast_symm (α := fun k => (E.U01.obj k).Carrier) (Int.sub_add_cancel n 1).symm,
          eq_cast_add F.U01 (Int.sub_add_cancel n 1)] at h
        rw [h]
        congr 1
        have hG : ∀ (m : Int) (hm : m = n) (u : (E.U01.obj n).Carrier),
            (hm ▸ (h01.h m).toFun ((E.U01.d m).toFun (hm.symm ▸ u)) : (F.U01.obj n).Carrier) =
              (h01.h n).toFun ((E.U01.d n).toFun u) := by
          intro m hm u; subst hm; rfl
        exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) b
      have hs0_n : (F.U01.obj n).sub ((F.r0.f n).toFun ((h0.h n).toFun a.1))
            ((h01.h n).toFun ((E.r0.f (n + 1)).toFun a.1)) =
          (F.U01.obj n).sub
            ((Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun ((s0 (n - 1)).toFun ((heq2 n).symm ▸ a.1)))
            ((s0 n).toFun ((E.U0.d (n + 1)).toFun a.1)) := by
        have h := congrArg (fun t => (Int.sub_add_cancel n 1) ▸ t) (hs0 (n - 1) ((heq2 n).symm ▸ a.1))
        rw [eq_cast_sub F.U01 (Int.sub_add_cancel n 1)] at h
        have hL : (Int.sub_add_cancel n 1) ▸ (γ0.h (n - 1 + 1)).toFun ((heq2 n).symm ▸ a.1) =
            (γ0.h n).toFun a.1 := by
          have hG : ∀ (m : Int) (hm : m = n) (hm1 : m + 1 = n + 1) (u : (E.U0.obj (n + 1)).Carrier),
              (hm ▸ (γ0.h m).toFun (hm1.symm ▸ u) : (F.U01.obj n).Carrier) = (γ0.h n).toFun u := by
            intro m hm hm1 u; subst hm; rfl
          exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) (heq2 n) a.1
        have hR : (Int.sub_add_cancel n 1) ▸ (s0 (n - 1 + 1)).toFun
              ((E.U0.d (n - 1 + 1 + 1)).toFun ((heq2 n).symm ▸ a.1)) =
            (s0 n).toFun ((E.U0.d (n + 1)).toFun a.1) := by
          have hG : ∀ (m : Int) (hm : m = n) (hm1 : m + 1 = n + 1) (u : (E.U0.obj (n + 1)).Carrier),
              (hm ▸ (s0 m).toFun ((E.U0.d (m + 1)).toFun (hm1.symm ▸ u)) : (F.U01.obj n).Carrier) =
                (s0 n).toFun ((E.U0.d (n + 1)).toFun u) := by
            intro m hm hm1 u; subst hm; rfl
          exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) (heq2 n) a.1
        rw [hL, hγ0_eq, hR] at h
        exact h
      have hs1_n : (F.U01.obj n).sub ((F.r1.f n).toFun ((h1.h n).toFun a.2.1))
            ((h01.h n).toFun ((E.r1.f (n + 1)).toFun a.2.1)) =
          (F.U01.obj n).sub
            ((Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun ((s1 (n - 1)).toFun ((heq2 n).symm ▸ a.2.1)))
            ((s1 n).toFun ((E.U1.d (n + 1)).toFun a.2.1)) := by
        have h := congrArg (fun t => (Int.sub_add_cancel n 1) ▸ t) (hs1 (n - 1) ((heq2 n).symm ▸ a.2.1))
        rw [eq_cast_sub F.U01 (Int.sub_add_cancel n 1)] at h
        have hL : (Int.sub_add_cancel n 1) ▸ (γ1.h (n - 1 + 1)).toFun ((heq2 n).symm ▸ a.2.1) =
            (γ1.h n).toFun a.2.1 := by
          have hG : ∀ (m : Int) (hm : m = n) (hm1 : m + 1 = n + 1) (u : (E.U1.obj (n + 1)).Carrier),
              (hm ▸ (γ1.h m).toFun (hm1.symm ▸ u) : (F.U01.obj n).Carrier) = (γ1.h n).toFun u := by
            intro m hm hm1 u; subst hm; rfl
          exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) (heq2 n) a.2.1
        have hR : (Int.sub_add_cancel n 1) ▸ (s1 (n - 1 + 1)).toFun
              ((E.U1.d (n - 1 + 1 + 1)).toFun ((heq2 n).symm ▸ a.2.1)) =
            (s1 n).toFun ((E.U1.d (n + 1)).toFun a.2.1) := by
          have hG : ∀ (m : Int) (hm : m = n) (hm1 : m + 1 = n + 1) (u : (E.U1.obj (n + 1)).Carrier),
              (hm ▸ (s1 m).toFun ((E.U1.d (m + 1)).toFun (hm1.symm ▸ u)) : (F.U01.obj n).Carrier) =
                (s1 n).toFun ((E.U1.d (n + 1)).toFun u) := by
            intro m hm hm1 u; subst hm; rfl
          exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) (heq2 n) a.2.1
        rw [hL, hγ1_eq, hR] at h
        exact h
      -- Simplify the second term's casts
      have hTerm2_h01 : (h01.h (n + 1 - 1)).toFun
            ((Int.sub_add_cancel (n + 1) 1).symm ▸ ((Int.add_sub_cancel (n + 1) 1) ▸
              ((Int.add_sub_cancel (n + 1) 1).symm ▸
                (E.U01.obj (n + 1)).sub
                  ((E.U01.obj (n + 1)).sub ((E.r1.f (n + 1)).toFun a.2.1) ((E.r0.f (n + 1)).toFun a.1))
                  ((Int.sub_add_cancel (n + 1) 1) ▸ (E.U01.d (n + 1 - 1)).toFun a.2.2)))) =
          (Int.add_sub_cancel n 1).symm ▸ (h01.h n).toFun
            ((E.U01.obj (n + 1)).sub
              ((E.U01.obj (n + 1)).sub ((E.r1.f (n + 1)).toFun a.2.1) ((E.r0.f (n + 1)).toFun a.1))
              ((E.U01.d n).toFun b)) := by
        rw [eq_cast_symm (α := fun k => (E.U01.obj k).Carrier) (Int.add_sub_cancel (n + 1) 1).symm,
          eq_cast_d E.U01 (Int.add_sub_cancel n 1) (Int.sub_add_cancel (n + 1) 1) a.2.2]
        have hG : ∀ (m : Int) (hm : n = m) (hm1 : n + 1 = m + 1) (u : (E.U01.obj (n + 1)).Carrier),
            (h01.h m).toFun (hm1 ▸ u) = hm ▸ (h01.h n).toFun u := by
          intro m hm hm1 u; subst hm; rfl
        exact hG (n + 1 - 1) (Int.add_sub_cancel n 1).symm (Int.sub_add_cancel (n + 1) 1).symm _
      have hTerm2_s1 : (s1 (n + 1 - 1)).toFun ((heq2 (n + 1)).symm ▸ (E.U1.d (n + 1)).toFun a.2.1) =
          (Int.add_sub_cancel n 1).symm ▸ (s1 n).toFun ((E.U1.d (n + 1)).toFun a.2.1) := by
        have hG : ∀ (m : Int) (hm : n = m) (hm2 : m + 1 + 1 = n + 1 + 1) (u : (E.U1.obj (n + 1 + 1)).Carrier),
            (s1 m).toFun (hm2.symm ▸ u) = hm ▸ (s1 n).toFun u := by
          intro m hm hm2 u; subst hm; rfl
        exact hG (n + 1 - 1) (Int.add_sub_cancel n 1).symm (heq2 (n + 1)) _
      have hTerm2_s0 : (s0 (n + 1 - 1)).toFun ((heq2 (n + 1)).symm ▸ (E.U0.d (n + 1)).toFun a.1) =
          (Int.add_sub_cancel n 1).symm ▸ (s0 n).toFun ((E.U0.d (n + 1)).toFun a.1) := by
        have hG : ∀ (m : Int) (hm : n = m) (hm2 : m + 1 + 1 = n + 1 + 1) (u : (E.U0.obj (n + 1 + 1)).Carrier),
            (s0 m).toFun (hm2.symm ▸ u) = hm ▸ (s0 n).toFun u := by
          intro m hm hm2 u; subst hm; rfl
        exact hG (n + 1 - 1) (Int.add_sub_cancel n 1).symm (heq2 (n + 1)) _
      rw [hTerm2_h01, hTerm2_s1, hTerm2_s0]
      -- Now transport everything into F.U01.obj n
      have hMain : (F.U01.obj n).sub ((φ.m01.f n).toFun b) ((ψ.m01.f n).toFun b) =
          (F.U01.obj n).add
            ((F.U01.obj n).sub
              ((F.U01.obj n).sub ((F.r1.f n).toFun ((h1.h n).toFun a.2.1))
                ((F.r0.f n).toFun ((h0.h n).toFun a.1)))
              ((Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun
                ((F.U01.obj (n - 1)).add
                  ((F.U01.obj (n - 1)).neg ((h01.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ b)))
                  ((F.U01.obj (n - 1)).sub
                    ((s1 (n - 1)).toFun ((heq2 n).symm ▸ a.2.1))
                    ((s0 (n - 1)).toFun ((heq2 n).symm ▸ a.1))))))
            ((F.U01.obj n).add
              ((F.U01.obj n).neg ((h01.h n).toFun
                ((E.U01.obj (n + 1)).sub
                  ((E.U01.obj (n + 1)).sub ((E.r1.f (n + 1)).toFun a.2.1) ((E.r0.f (n + 1)).toFun a.1))
                  ((E.U01.d n).toFun b))))
              ((F.U01.obj n).sub
                ((s1 n).toFun ((E.U1.d (n + 1)).toFun a.2.1))
                ((s0 n).toFun ((E.U0.d (n + 1)).toFun a.1)))) := by
        rw [(F.U01.d (n - 1)).map_add, rlin_map_neg, rlin_map_sub,
          eq_cast_add F.U01 (Int.sub_add_cancel n 1),
          eq_cast_neg F.U01 (Int.sub_add_cancel n 1),
          eq_cast_sub F.U01 (Int.sub_add_cancel n 1),
          rlin_map_sub, rlin_map_sub, hHom_b]
        let M := F.U01.obj n
        let R1 := (F.r1.f n).toFun ((h1.h n).toFun a.2.1)
        let R0 := (F.r0.f n).toFun ((h0.h n).toFun a.1)
        let H1 := (h01.h n).toFun ((E.r1.f (n + 1)).toFun a.2.1)
        let H0 := (h01.h n).toFun ((E.r0.f (n + 1)).toFun a.1)
        let D1 := (Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun ((h01.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ b))
        let D2 := (h01.h n).toFun ((E.U01.d n).toFun b)
        let DS1 := (Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun ((s1 (n - 1)).toFun ((heq2 n).symm ▸ a.2.1))
        let DS0 := (Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun ((s0 (n - 1)).toFun ((heq2 n).symm ▸ a.1))
        let SD1 := (s1 n).toFun ((E.U1.d (n + 1)).toFun a.2.1)
        let SD0 := (s0 n).toFun ((E.U0.d (n + 1)).toFun a.1)
        -- Key identities: R1 - H1 = DS1 - SD1 and R0 - H0 = DS0 - SD0
        have hKey : M.add (M.sub (M.sub R1 R0) (M.sub DS1 DS0))
            (M.add (M.neg (M.sub H1 H0)) (M.sub SD1 SD0)) = M.zero := by
          have hStepA : M.add (M.sub (M.sub R1 R0) (M.sub DS1 DS0))
              (M.add (M.neg (M.sub H1 H0)) (M.sub SD1 SD0)) =
            M.sub (M.sub (M.sub R1 H1) (M.sub DS1 SD1))
              (M.sub (M.sub R0 H0) (M.sub DS0 SD0)) := by
            change M.add (M.add (M.add R1 (M.neg R0)) (M.neg (M.add DS1 (M.neg DS0))))
                (M.add (M.neg (M.add H1 (M.neg H0))) (M.add SD1 (M.neg SD0))) =
              M.add (M.add (M.add R1 (M.neg H1)) (M.neg (M.add DS1 (M.neg SD1))))
                (M.neg (M.add (M.add R0 (M.neg H0)) (M.neg (M.add DS0 (M.neg SD0)))))
            rw [rm_neg_add, rm_neg_add, rm_neg_add, rm_neg_add, rm_neg_add, rm_neg_add,
              rm_neg_neg, rm_neg_neg, rm_neg_neg, rm_neg_neg]
            rw [rm_add4 M (M.add R1 (M.neg R0)) (M.add (M.neg DS1) DS0)
                (M.add (M.neg H1) H0) (M.add SD1 (M.neg SD0)),
              rm_add4 M R1 (M.neg R0) (M.neg H1) H0,
              rm_add4 M (M.neg DS1) DS0 SD1 (M.neg SD0),
              rm_add4 M (M.add R1 (M.neg H1)) (M.add (M.neg R0) H0)
                (M.add (M.neg DS1) SD1) (M.add DS0 (M.neg SD0))]
            congr 1
            rw [rm_neg_add, rm_neg_neg, M.add_comm (M.neg R0) H0,
              M.add_comm (M.add H0 (M.neg R0)) (M.add DS0 (M.neg SD0))]
          rw [hStepA, hs1_n, hs0_n, rm_sub_self, rm_sub_self, rm_sub_self]
        -- Now rearrange the main goal to isolate hKey + (D1 + D2)
        have hRearr :
            M.add (M.sub (M.sub R1 R0) (M.add (M.neg D1) (M.sub DS1 DS0)))
              (M.add (M.neg (M.sub (M.sub H1 H0) D2)) (M.sub SD1 SD0)) =
            M.add (M.add (M.sub (M.sub R1 R0) (M.sub DS1 DS0))
                (M.add (M.neg (M.sub H1 H0)) (M.sub SD1 SD0)))
              (M.add D1 D2) := by
          change M.add (M.add (M.sub R1 R0) (M.neg (M.add (M.neg D1) (M.sub DS1 DS0))))
              (M.add (M.neg (M.add (M.sub H1 H0) (M.neg D2))) (M.sub SD1 SD0)) =
            M.add (M.add (M.add (M.sub R1 R0) (M.neg (M.sub DS1 DS0)))
                (M.add (M.neg (M.sub H1 H0)) (M.sub SD1 SD0)))
              (M.add D1 D2)
          rw [rm_neg_add, rm_neg_neg, rm_neg_add, rm_neg_neg]
          rw [M.add_comm D1 (M.neg (M.sub DS1 DS0)), ← M.add_assoc (M.sub R1 R0),
            M.add_assoc (M.neg (M.sub H1 H0)) D2,
            M.add_comm D2 (M.sub SD1 SD0), ← M.add_assoc (M.neg (M.sub H1 H0)),
            rm_add4 M (M.add (M.sub R1 R0) (M.neg (M.sub DS1 DS0))) D1
              (M.add (M.neg (M.sub H1 H0)) (M.sub SD1 SD0)) D2]
        rw [hRearr, hKey, M.zero_add]
      have hMain' := congrArg (fun t => (Int.add_sub_cancel n 1).symm ▸ t) hMain
      rw [eq_cast_sub F.U01 (Int.add_sub_cancel n 1).symm,
        eq_cast_chainmap φ.m01 (Int.add_sub_cancel n 1).symm,
        eq_cast_chainmap ψ.m01 (Int.add_sub_cancel n 1).symm,
        eq_cast_symm (α := fun k => (E.U01.obj k).Carrier) (Int.add_sub_cancel n 1),
        eq_cast_add F.U01 (Int.add_sub_cancel n 1).symm] at hMain'
      change (F.U01.obj (n + 1 - 1)).sub ((φ.m01.f (n + 1 - 1)).toFun a.2.2) ((ψ.m01.f (n + 1 - 1)).toFun a.2.2) = _
      rw [hMain']
      congr 1
      rw [eq_cast_add F.U01 (Int.add_sub_cancel n 1).symm,
        eq_cast_neg F.U01 (Int.add_sub_cancel n 1).symm,
        eq_cast_sub F.U01 (Int.add_sub_cancel n 1).symm]
  }⟩

/-- Proof of (2a): patching on a 2-open cover and homotopy invariance of the Čech global complex. -/
private theorem proof_2a {k : Type} [Field k] (X : RingedCover2 k)
    (E0 : Complex X.R0) (E1 : Complex X.R1) (E01 E01' : Complex X.R01)
    (r0 : SemiChainMap X.res0 E0 E01) (r1' : SemiChainMap X.res1 E1 E01')
    (φ01 ψ01 : ChainMap E01 E01')
    (_hφ : φ01.IsQuasiIso) (_hψ : ψ01.IsQuasiIso) (hH : Nonempty (ChainHomotopy φ01 ψ01)) :
    ∃ (E E' : Cover2Complex X),
      E.U0 = E0 ∧ E.U1 = E1 ∧ E'.U0 = E0 ∧ E'.U1 = E1 ∧
      (cech2 E).ChainIso (cech2 E') := by
  rcases hH with ⟨H⟩
  let E : Cover2Complex X := ⟨E0, E1, E01', compSemiLeft φ01 r0, r1'⟩
  let E' : Cover2Complex X := ⟨E0, E1, E01', compSemiLeft ψ01 r0, r1'⟩
  refine ⟨E, E', rfl, rfl, rfl, rfl, ?_⟩
  let T : ChainMap (cech2 E) (cech2 E') := {
    f := fun n => {
      toFun := fun a =>
        (a.1, a.2.1,
         (E01'.obj (n - 1)).add a.2.2
           ((H.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ (r0.f n).toFun a.1)))
      map_add := fun a b => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        dsimp only [cech2, cech2Mod, E, E']
        rw [(r0.f n).map_add, eq_cast_add E01 (Int.sub_add_cancel n 1).symm,
          (H.h (n - 1)).map_add, rm_add4]
      map_smul := fun c a => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        dsimp only [cech2, cech2Mod, E, E']
        rw [(r0.f n).map_smul, X.alg_res0, eq_cast_smul E01 (Int.sub_add_cancel n 1).symm,
          (H.h (n - 1)).map_smul, ← (E01'.obj (n - 1)).smul_add]
    }
    comm := fun n a => by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      dsimp only [cech2, cech2Diff, E, E', compSemiLeft]
      have hH_n : (E01'.obj n).sub ((φ01.f n).toFun ((r0.f n).toFun a.1))
            ((ψ01.f n).toFun ((r0.f n).toFun a.1)) =
          (E01'.obj n).add
            ((Int.sub_add_cancel n 1) ▸ (E01'.d (n - 1)).toFun
              ((H.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ (r0.f n).toFun a.1)))
            ((H.h n).toFun ((E01.d n).toFun ((r0.f n).toFun a.1))) := by
        have h := congrArg (fun t => (Int.sub_add_cancel n 1) ▸ t)
          (H.homotopy (n - 1) ((Int.sub_add_cancel n 1).symm ▸ (r0.f n).toFun a.1))
        rw [eq_cast_sub E01' (Int.sub_add_cancel n 1),
          eq_cast_chainmap φ01 (Int.sub_add_cancel n 1),
          eq_cast_chainmap ψ01 (Int.sub_add_cancel n 1),
          eq_cast_symm (α := fun k => (E01.obj k).Carrier) (Int.sub_add_cancel n 1).symm,
          eq_cast_add E01' (Int.sub_add_cancel n 1)] at h
        rw [h]
        congr 1
        have hG : ∀ (m : Int) (hm : m = n) (u : (E01.obj n).Carrier),
            (hm ▸ (H.h m).toFun ((E01.d m).toFun (hm.symm ▸ u)) : (E01'.obj n).Carrier) =
              (H.h n).toFun ((E01.d n).toFun u) := by
          intro m hm u; subst hm; rfl
        exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) ((r0.f n).toFun a.1)
      have hH_shift : (H.h (n + 1 - 1)).toFun
            ((Int.sub_add_cancel (n + 1) 1).symm ▸ (r0.f (n + 1)).toFun ((E0.d n).toFun a.1)) =
          (Int.add_sub_cancel n 1).symm ▸ (H.h n).toFun ((E01.d n).toFun ((r0.f n).toFun a.1)) := by
        rw [← r0.comm]
        have hG : ∀ (m : Int) (hm : n = m) (hm1 : n + 1 = m + 1) (u : (E01.obj (n + 1)).Carrier),
            (H.h m).toFun (hm1 ▸ u) = hm ▸ (H.h n).toFun u := by
          intro m hm hm1 u; subst hm; rfl
        exact hG (n + 1 - 1) (Int.add_sub_cancel n 1).symm (Int.sub_add_cancel (n + 1) 1).symm _
      rw [hH_shift, ← eq_cast_add E01' (Int.add_sub_cancel n 1).symm]
      congr 1
      rw [(E01'.d (n - 1)).map_add, eq_cast_add E01' (Int.sub_add_cancel n 1)]
      let M := E01'.obj n
      let R1 := (r1'.f n).toFun a.2.1
      let P0 := (φ01.f n).toFun ((r0.f n).toFun a.1)
      let Q0 := (ψ01.f n).toFun ((r0.f n).toFun a.1)
      let DB := (Int.sub_add_cancel n 1) ▸ (E01'.d (n - 1)).toFun a.2.2
      let DH := (Int.sub_add_cancel n 1) ▸ (E01'.d (n - 1)).toFun
        ((H.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ (r0.f n).toFun a.1))
      let HD := (H.h n).toFun ((E01.d n).toFun ((r0.f n).toFun a.1))
      have hEq : M.add Q0 (M.add DH HD) = P0 := by
        rw [← hH_n, M.add_comm, rm_add_sub_cancel]
      change M.add (M.add R1 (M.neg Q0)) (M.neg (M.add DB DH)) =
        M.add (M.add (M.add R1 (M.neg P0)) (M.neg DB)) HD
      rw [← hEq, rm_neg_add, rm_neg_add, rm_neg_add]
      -- Cancel HD with -HD on RHS
      have hR : M.add (M.add (M.add R1 (M.add (M.neg Q0) (M.add (M.neg DH) (M.neg HD)))) (M.neg DB)) HD =
          M.add (M.add (M.add R1 (M.neg Q0)) (M.neg DH)) (M.neg DB) := by
        rw [← M.add_assoc R1 (M.neg Q0), ← M.add_assoc (M.add R1 (M.neg Q0)) (M.neg DH),
          M.add_assoc _ (M.neg HD) (M.neg DB), M.add_comm (M.neg HD) (M.neg DB),
          ← M.add_assoc _ (M.neg DB) (M.neg HD),
          M.add_assoc _ (M.neg HD) HD, M.add_left_neg, M.add_zero]
      rw [hR, M.add_assoc (M.add R1 (M.neg Q0)), M.add_comm (M.neg DH) (M.neg DB),
        ← M.add_assoc (M.add R1 (M.neg Q0))]
  }
  let Tinv : ChainMap (cech2 E') (cech2 E) := {
    f := fun n => {
      toFun := fun a =>
        (a.1, a.2.1,
         (E01'.obj (n - 1)).sub a.2.2
           ((H.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ (r0.f n).toFun a.1)))
      map_add := fun a b => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        dsimp only [cech2, cech2Mod, E, E']
        rw [(r0.f n).map_add, eq_cast_add E01 (Int.sub_add_cancel n 1).symm,
          (H.h (n - 1)).map_add, rm_sub_add_distrib]
      map_smul := fun c a => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        dsimp only [cech2, cech2Mod, E, E']
        rw [(r0.f n).map_smul, X.alg_res0, eq_cast_smul E01 (Int.sub_add_cancel n 1).symm,
          (H.h (n - 1)).map_smul, ← rm_smul_sub]
    }
    comm := fun n a => by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      dsimp only [cech2, cech2Diff, E, E', compSemiLeft]
      have hH_n : (E01'.obj n).sub ((φ01.f n).toFun ((r0.f n).toFun a.1))
            ((ψ01.f n).toFun ((r0.f n).toFun a.1)) =
          (E01'.obj n).add
            ((Int.sub_add_cancel n 1) ▸ (E01'.d (n - 1)).toFun
              ((H.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ (r0.f n).toFun a.1)))
            ((H.h n).toFun ((E01.d n).toFun ((r0.f n).toFun a.1))) := by
        have h := congrArg (fun t => (Int.sub_add_cancel n 1) ▸ t)
          (H.homotopy (n - 1) ((Int.sub_add_cancel n 1).symm ▸ (r0.f n).toFun a.1))
        rw [eq_cast_sub E01' (Int.sub_add_cancel n 1),
          eq_cast_chainmap φ01 (Int.sub_add_cancel n 1),
          eq_cast_chainmap ψ01 (Int.sub_add_cancel n 1),
          eq_cast_symm (α := fun k => (E01.obj k).Carrier) (Int.sub_add_cancel n 1).symm,
          eq_cast_add E01' (Int.sub_add_cancel n 1)] at h
        rw [h]
        congr 1
        have hG : ∀ (m : Int) (hm : m = n) (u : (E01.obj n).Carrier),
            (hm ▸ (H.h m).toFun ((E01.d m).toFun (hm.symm ▸ u)) : (E01'.obj n).Carrier) =
              (H.h n).toFun ((E01.d n).toFun u) := by
          intro m hm u; subst hm; rfl
        exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) ((r0.f n).toFun a.1)
      have hH_shift : (H.h (n + 1 - 1)).toFun
            ((Int.sub_add_cancel (n + 1) 1).symm ▸ (r0.f (n + 1)).toFun ((E0.d n).toFun a.1)) =
          (Int.add_sub_cancel n 1).symm ▸ (H.h n).toFun ((E01.d n).toFun ((r0.f n).toFun a.1)) := by
        rw [← r0.comm]
        have hG : ∀ (m : Int) (hm : n = m) (hm1 : n + 1 = m + 1) (u : (E01.obj (n + 1)).Carrier),
            (H.h m).toFun (hm1 ▸ u) = hm ▸ (H.h n).toFun u := by
          intro m hm hm1 u; subst hm; rfl
        exact hG (n + 1 - 1) (Int.add_sub_cancel n 1).symm (Int.sub_add_cancel (n + 1) 1).symm _
      rw [hH_shift, ← eq_cast_sub E01' (Int.add_sub_cancel n 1).symm]
      congr 1
      rw [rlin_map_sub, eq_cast_sub E01' (Int.sub_add_cancel n 1)]
      let M := E01'.obj n
      let R1 := (r1'.f n).toFun a.2.1
      let P0 := (φ01.f n).toFun ((r0.f n).toFun a.1)
      let Q0 := (ψ01.f n).toFun ((r0.f n).toFun a.1)
      let DB := (Int.sub_add_cancel n 1) ▸ (E01'.d (n - 1)).toFun a.2.2
      let DH := (Int.sub_add_cancel n 1) ▸ (E01'.d (n - 1)).toFun
        ((H.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ (r0.f n).toFun a.1))
      let HD := (H.h n).toFun ((E01.d n).toFun ((r0.f n).toFun a.1))
      have hEq : M.add Q0 (M.add DH HD) = P0 := by
        rw [← hH_n, M.add_comm, rm_add_sub_cancel]
      change M.add (M.add R1 (M.neg P0)) (M.neg (M.add DB (M.neg DH))) =
        M.add (M.add (M.add R1 (M.neg Q0)) (M.neg DB)) (M.neg HD)
      rw [← hEq, rm_neg_add, rm_neg_add, rm_neg_add, rm_neg_neg]
      rw [← M.add_assoc R1 (M.neg Q0), ← M.add_assoc (M.add R1 (M.neg Q0)) (M.neg DH),
        M.add_assoc _ (M.neg HD) (M.add (M.neg DB) DH),
        M.add_comm (M.neg HD), ← M.add_assoc _ (M.add (M.neg DB) DH) (M.neg HD)]
      congr 1
      rw [M.add_comm (M.neg DB) DH, ← M.add_assoc _ DH (M.neg DB),
        M.add_assoc (M.add R1 (M.neg Q0)) (M.neg DH) DH, M.add_left_neg, M.add_zero]
  }
  refine ⟨T, Tinv, ?_, ?_⟩
  · intro n ⟨a0, a1, a2⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact rm_sub_add_cancel (E01'.obj (n - 1)) a2 _
  · intro n ⟨a0, a1, a2⟩
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact rm_add_sub_cancel (E01'.obj (n - 1)) a2 _

/-- Proof of (3a): gluing local morphisms on a 2-open cover from overlap homotopies. -/
private theorem proof_3a {k : Type} [Field k] (X : RingedCover2 k) (E F : Cover2Complex X)
    (φ0 : ChainMap E.U0 F.U0) (φ1 : ChainMap E.U1 F.U1) (φ01 : ChainMap E.U01 F.U01)
    (hH0 : Nonempty (SemiChainHomotopy (compSemiRight F.r0 φ0) (compSemiLeft φ01 E.r0)))
    (hH1 : Nonempty (SemiChainHomotopy (compSemiRight F.r1 φ1) (compSemiLeft φ01 E.r1))) :
    ∃ Φ : ChainMap (cech2 E) (cech2 F),
      (∀ n a, ((Φ.f n).toFun a).1 = (φ0.f n).toFun a.1) ∧
      (∀ n a, ((Φ.f n).toFun a).2.1 = (φ1.f n).toFun a.2.1) := by
  rcases hH0 with ⟨H0⟩
  rcases hH1 with ⟨H1⟩
  let Φ : ChainMap (cech2 E) (cech2 F) := {
    f := fun n => {
      toFun := fun a =>
        ((φ0.f n).toFun a.1,
         (φ1.f n).toFun a.2.1,
         (F.U01.obj (n - 1)).add ((φ01.f (n - 1)).toFun a.2.2)
           ((F.U01.obj (n - 1)).sub
             ((H1.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ a.2.1))
             ((H0.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ a.1))))
      map_add := fun a b => by
        refine Prod.ext ((φ0.f n).map_add _ _) (Prod.ext ((φ1.f n).map_add _ _) ?_)
        dsimp only [cech2, cech2Mod]
        rw [(φ01.f (n - 1)).map_add,
          eq_cast_add E.U1 (Int.sub_add_cancel n 1).symm,
          eq_cast_add E.U0 (Int.sub_add_cancel n 1).symm,
          (H1.h (n - 1)).map_add, (H0.h (n - 1)).map_add,
          rm_sub_add_distrib, rm_add4]
      map_smul := fun c a => by
        refine Prod.ext ((φ0.f n).map_smul _ _) (Prod.ext ((φ1.f n).map_smul _ _) ?_)
        dsimp only [cech2, cech2Mod]
        rw [(φ01.f (n - 1)).map_smul,
          eq_cast_smul E.U1 (Int.sub_add_cancel n 1).symm,
          eq_cast_smul E.U0 (Int.sub_add_cancel n 1).symm,
          (H1.h (n - 1)).map_smul, (H0.h (n - 1)).map_smul,
          X.alg_res1, X.alg_res0, ← rm_smul_sub, ← (F.U01.obj (n - 1)).smul_add]
    }
    comm := fun n a => by
      refine Prod.ext (φ0.comm n a.1) (Prod.ext (φ1.comm n a.2.1) ?_)
      dsimp only [cech2, cech2Diff]
      have hH0_n : (F.U01.obj n).sub ((F.r0.f n).toFun ((φ0.f n).toFun a.1))
            ((φ01.f n).toFun ((E.r0.f n).toFun a.1)) =
          (F.U01.obj n).add
            ((Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun
              ((H0.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ a.1)))
            ((H0.h n).toFun ((E.U0.d n).toFun a.1)) := by
        have h := congrArg (fun t => (Int.sub_add_cancel n 1) ▸ t)
          (H0.homotopy (n - 1) ((Int.sub_add_cancel n 1).symm ▸ a.1))
        dsimp only [compSemiRight, compSemiLeft] at h
        rw [eq_cast_sub F.U01 (Int.sub_add_cancel n 1),
          eq_cast_semichain F.r0 (Int.sub_add_cancel n 1),
          eq_cast_chainmap φ0 (Int.sub_add_cancel n 1),
          eq_cast_chainmap φ01 (Int.sub_add_cancel n 1),
          eq_cast_semichain E.r0 (Int.sub_add_cancel n 1),
          eq_cast_symm (α := fun k => (E.U0.obj k).Carrier) (Int.sub_add_cancel n 1).symm,
          eq_cast_add F.U01 (Int.sub_add_cancel n 1)] at h
        rw [h]
        congr 1
        have hG : ∀ (m : Int) (hm : m = n) (u : (E.U0.obj n).Carrier),
            (hm ▸ (H0.h m).toFun ((E.U0.d m).toFun (hm.symm ▸ u)) : (F.U01.obj n).Carrier) =
              (H0.h n).toFun ((E.U0.d n).toFun u) := by
          intro m hm u; subst hm; rfl
        exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) a.1
      have hH1_n : (F.U01.obj n).sub ((F.r1.f n).toFun ((φ1.f n).toFun a.2.1))
            ((φ01.f n).toFun ((E.r1.f n).toFun a.2.1)) =
          (F.U01.obj n).add
            ((Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun
              ((H1.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ a.2.1)))
            ((H1.h n).toFun ((E.U1.d n).toFun a.2.1)) := by
        have h := congrArg (fun t => (Int.sub_add_cancel n 1) ▸ t)
          (H1.homotopy (n - 1) ((Int.sub_add_cancel n 1).symm ▸ a.2.1))
        dsimp only [compSemiRight, compSemiLeft] at h
        rw [eq_cast_sub F.U01 (Int.sub_add_cancel n 1),
          eq_cast_semichain F.r1 (Int.sub_add_cancel n 1),
          eq_cast_chainmap φ1 (Int.sub_add_cancel n 1),
          eq_cast_chainmap φ01 (Int.sub_add_cancel n 1),
          eq_cast_semichain E.r1 (Int.sub_add_cancel n 1),
          eq_cast_symm (α := fun k => (E.U1.obj k).Carrier) (Int.sub_add_cancel n 1).symm,
          eq_cast_add F.U01 (Int.sub_add_cancel n 1)] at h
        rw [h]
        congr 1
        have hG : ∀ (m : Int) (hm : m = n) (u : (E.U1.obj n).Carrier),
            (hm ▸ (H1.h m).toFun ((E.U1.d m).toFun (hm.symm ▸ u)) : (F.U01.obj n).Carrier) =
              (H1.h n).toFun ((E.U1.d n).toFun u) := by
          intro m hm u; subst hm; rfl
        exact hG (n - 1 + 1) (Int.sub_add_cancel n 1) a.2.1
      have hH1_shift : (H1.h (n + 1 - 1)).toFun
            ((Int.sub_add_cancel (n + 1) 1).symm ▸ (E.U1.d n).toFun a.2.1) =
          (Int.add_sub_cancel n 1).symm ▸ (H1.h n).toFun ((E.U1.d n).toFun a.2.1) := by
        have hG : ∀ (m : Int) (hm : n = m) (hm1 : n + 1 = m + 1) (u : (E.U1.obj (n + 1)).Carrier),
            (H1.h m).toFun (hm1 ▸ u) = hm ▸ (H1.h n).toFun u := by
          intro m hm hm1 u; subst hm; rfl
        exact hG (n + 1 - 1) (Int.add_sub_cancel n 1).symm (Int.sub_add_cancel (n + 1) 1).symm _
      have hH0_shift : (H0.h (n + 1 - 1)).toFun
            ((Int.sub_add_cancel (n + 1) 1).symm ▸ (E.U0.d n).toFun a.1) =
          (Int.add_sub_cancel n 1).symm ▸ (H0.h n).toFun ((E.U0.d n).toFun a.1) := by
        have hG : ∀ (m : Int) (hm : n = m) (hm1 : n + 1 = m + 1) (u : (E.U0.obj (n + 1)).Carrier),
            (H0.h m).toFun (hm1 ▸ u) = hm ▸ (H0.h n).toFun u := by
          intro m hm hm1 u; subst hm; rfl
        exact hG (n + 1 - 1) (Int.add_sub_cancel n 1).symm (Int.sub_add_cancel (n + 1) 1).symm _
      rw [hH1_shift, hH0_shift,
        ← eq_cast_chainmap φ01 (Int.add_sub_cancel n 1).symm,
        ← eq_cast_sub F.U01 (Int.add_sub_cancel n 1).symm,
        ← eq_cast_add F.U01 (Int.add_sub_cancel n 1).symm]
      congr 1
      rw [(F.U01.d (n - 1)).map_add, rlin_map_sub,
        eq_cast_add F.U01 (Int.sub_add_cancel n 1),
        eq_cast_sub F.U01 (Int.sub_add_cancel n 1),
        rlin_map_sub, rlin_map_sub,
        ← eq_cast_chainmap φ01 (Int.sub_add_cancel n 1), φ01.comm]
      let M := F.U01.obj n
      let L1 := (F.r1.f n).toFun ((φ1.f n).toFun a.2.1)
      let L0 := (F.r0.f n).toFun ((φ0.f n).toFun a.1)
      let R1 := (φ01.f n).toFun ((E.r1.f n).toFun a.2.1)
      let R0 := (φ01.f n).toFun ((E.r0.f n).toFun a.1)
      let DB := (Int.sub_add_cancel n 1) ▸ (φ01.f (n - 1 + 1)).toFun ((E.U01.d (n - 1)).toFun a.2.2)
      let D1 := (Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun ((H1.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ a.2.1))
      let D0 := (Int.sub_add_cancel n 1) ▸ (F.U01.d (n - 1)).toFun ((H0.h (n - 1)).toFun ((Int.sub_add_cancel n 1).symm ▸ a.1))
      let S1 := (H1.h n).toFun ((E.U1.d n).toFun a.2.1)
      let S0 := (H0.h n).toFun ((E.U0.d n).toFun a.1)
      have hL1 : L1 = M.add R1 (M.add D1 S1) := by
        rw [← hH1_n, M.add_comm, rm_add_sub_cancel]
      have hL0 : L0 = M.add R0 (M.add D0 S0) := by
        rw [← hH0_n, M.add_comm, rm_add_sub_cancel]
      change M.add (M.add L1 (M.neg L0)) (M.neg (M.add DB (M.add D1 (M.neg D0)))) =
        M.add (M.add (M.add R1 (M.neg R0)) (M.neg DB)) (M.add S1 (M.neg S0))
      rw [hL1, hL0, rm_neg_add, rm_neg_add, rm_neg_add, rm_neg_add, rm_neg_neg,
        rm_add4 M R1 (M.add D1 S1) (M.neg R0) (M.add (M.neg D0) (M.neg S0)),
        rm_add4 M D1 S1 (M.neg D0) (M.neg S0),
        M.add_assoc (M.add R1 (M.neg R0)),
        M.add_assoc (M.add R1 (M.neg R0)),
        M.add_comm (M.neg DB) (M.add (M.neg D1) D0),
        ← M.add_assoc (M.add (M.add D1 (M.neg D0)) (M.add S1 (M.neg S0))),
        M.add_comm (M.add D1 (M.neg D0)) (M.add S1 (M.neg S0)),
        M.add_assoc (M.add S1 (M.neg S0)),
        rm_add4 M D1 (M.neg D0) (M.neg D1) D0,
        rm_add_right_neg, M.add_left_neg, M.zero_add, M.add_zero,
        M.add_comm (M.add S1 (M.neg S0)) (M.neg DB),
        ← M.add_assoc (M.add R1 (M.neg R0))]
  }
  exact ⟨Φ, fun _ _ => rfl, fun _ _ => rfl⟩


/-! ## Section 4: Purely Constructive Monoid Algebras, Subrings, and Free Modules -/

private abbrev mkCommRing {α : Type} (zero one : α) (add mul : α → α → α) (neg : α → α)
    (add_assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (zero_add : ∀ a, add zero a = a)
    (add_zero : ∀ a, add a zero = a)
    (neg_add_cancel : ∀ a, add (neg a) a = zero)
    (add_comm : ∀ a b, add a b = add b a)
    (mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (one_mul : ∀ a, mul one a = a)
    (mul_one : ∀ a, mul a one = a)
    (mul_comm : ∀ a b, mul a b = mul b a)
    (left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
    (zero_mul : ∀ a, mul zero a = zero) : CommRing α :=
  letI : Zero α := ⟨zero⟩
  letI : One α := ⟨one⟩
  letI : Add α := ⟨add⟩
  letI : Mul α := ⟨mul⟩
  letI : Neg α := ⟨neg⟩
  { zero := zero
    one := one
    add := add
    mul := mul
    neg := neg
    nsmul := nsmulRec
    zsmul := zsmulRec
    npow := npowRec
    add_assoc := add_assoc
    zero_add := zero_add
    add_zero := add_zero
    neg_add_cancel := neg_add_cancel
    add_comm := add_comm
    mul_assoc := mul_assoc
    one_mul := one_mul
    mul_one := mul_one
    mul_comm := mul_comm
    left_distrib := left_distrib
    right_distrib := fun a b c => by
      change mul (add a b) c = add (mul a c) (mul b c)
      rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]
    zero_mul := zero_mul
    mul_zero := fun a => by
      change mul a zero = zero
      rw [mul_comm, zero_mul] }

/-- An additive abelian group with decidable equality (used as exponents for Laurent rings). -/
private structure ExpGrp (E : Type) where
  dec : DecidableEq E
  e0 : E
  eadd : E → E → E
  eneg : E → E
  eadd_assoc : ∀ a b c, eadd (eadd a b) c = eadd a (eadd b c)
  eadd_comm : ∀ a b, eadd a b = eadd b a
  ezero_add : ∀ a, eadd e0 a = a
  eadd_zero : ∀ a, eadd a e0 = a
  eadd_left_neg : ∀ a, eadd (eneg a) a = e0

private def ExpGrp.esub {E : Type} (G : ExpGrp E) (a b : E) : E := G.eadd a (G.eneg b)

private lemma ExpGrp.eadd_eq_iff {E : Type} (G : ExpGrp E) (a b n : E) :
    G.eadd a b = n ↔ b = G.esub n a := by
  constructor
  · intro h
    rw [← h, ExpGrp.esub, G.eadd_comm a b, G.eadd_assoc, G.eadd_comm a (G.eneg a),
      G.eadd_left_neg, G.eadd_zero]
  · intro h
    rw [h, ExpGrp.esub, G.eadd_comm n (G.eneg a), ← G.eadd_assoc,
      G.eadd_comm a (G.eneg a), G.eadd_left_neg, G.ezero_add]

private def expInt : ExpGrp Int where
  dec := inferInstance
  e0 := 0
  eadd := (· + ·)
  eneg := (- ·)
  eadd_assoc := Int.add_assoc
  eadd_comm := Int.add_comm
  ezero_add := Int.zero_add
  eadd_zero := Int.add_zero
  eadd_left_neg := Int.add_left_neg

private def expInt2 : ExpGrp (Int × Int) where
  dec := inferInstance
  e0 := (0, 0)
  eadd := fun a b => (a.1 + b.1, a.2 + b.2)
  eneg := fun a => (-a.1, -a.2)
  eadd_assoc := fun a b c => Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  eadd_comm := fun a b => Prod.ext (Int.add_comm a.1 b.1) (Int.add_comm a.2 b.2)
  ezero_add := fun a => Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  eadd_zero := fun a => Prod.ext (Int.add_zero a.1) (Int.add_zero a.2)
  eadd_left_neg := fun a => Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)

private lemma k_neg_add {k : Type} [Field k] (a b : k) : -(a + b) = -a + -b := by
  have h1 : (a + b) + (-a + -b) = 0 := by
    rw [add_assoc, ← add_assoc b, add_comm b (-a), add_assoc (-a), ← add_assoc,
      add_comm a (-a), neg_add_cancel, zero_add, add_comm b (-b), neg_add_cancel]
  have h2 := congrArg (fun t => -(a + b) + t) h1
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2.symm

/-- Evaluation of a formal list of monomials at exponent `n`. -/
private def listEval {k E : Type} [Field k] (G : ExpGrp E) : List (E × k) → E → k
  | [], _ => 0
  | (e, c) :: rest, n =>
    match G.dec e n with
    | isTrue _ => c + listEval G rest n
    | isFalse _ => listEval G rest n

private lemma listEval_append {k E : Type} [Field k] (G : ExpGrp E)
    (L1 L2 : List (E × k)) (n : E) :
    listEval G (L1 ++ L2) n = listEval G L1 n + listEval G L2 n := by
  induction L1 with
  | nil => exact (zero_add _).symm
  | cons p rest ih =>
    rcases p with ⟨e, c⟩
    dsimp only [List.cons_append, listEval]
    cases G.dec e n with
    | isTrue _ => rw [ih, add_assoc]
    | isFalse _ => exact ih

private lemma listEval_neg {k E : Type} [Field k] (G : ExpGrp E)
    (L : List (E × k)) (n : E) :
    listEval G (L.map fun p => (p.1, -p.2)) n = -listEval G L n := by
  induction L with
  | nil => exact neg_zero.symm
  | cons p rest ih =>
    rcases p with ⟨e, c⟩
    rw [List.map_cons]
    dsimp only [listEval]
    cases G.dec e n with
    | isTrue _ => rw [ih, k_neg_add]
    | isFalse _ => exact ih

private lemma listEval_scaleShift {k E : Type} [Field k] (G : ExpGrp E)
    (a : E) (c : k) (L : List (E × k)) (n : E) :
    listEval G (L.map fun q => (G.eadd a q.1, c * q.2)) n = c * listEval G L (G.esub n a) := by
  induction L with
  | nil => exact (mul_zero c).symm
  | cons q rest ih =>
    rcases q with ⟨b, d⟩
    rw [List.map_cons]
    dsimp only [listEval]
    have hiff := G.eadd_eq_iff a b n
    cases G.dec (G.eadd a b) n with
    | isTrue ht =>
      cases G.dec b (G.esub n a) with
      | isTrue _ => rw [ih, mul_add]
      | isFalse hf => exact absurd (hiff.mp ht) hf
    | isFalse hf =>
      cases G.dec b (G.esub n a) with
      | isTrue ht => exact absurd (hiff.mpr ht) hf
      | isFalse _ => exact ih

private def listMul {k E : Type} [Field k] (G : ExpGrp E) (L1 L2 : List (E × k)) : List (E × k) :=
  L1.flatMap fun p => L2.map fun q => (G.eadd p.1 q.1, p.2 * q.2)

private lemma listEval_mul_cons {k E : Type} [Field k] (G : ExpGrp E)
    (p : E × k) (L1 L2 : List (E × k)) (n : E) :
    listEval G (listMul G (p :: L1) L2) n =
      p.2 * listEval G L2 (G.esub n p.1) + listEval G (listMul G L1 L2) n := by
  change listEval G ((L2.map fun q => (G.eadd p.1 q.1, p.2 * q.2)) ++ listMul G L1 L2) n = _
  rw [listEval_append, listEval_scaleShift]

private lemma listEval_mul_comm {k E : Type} [Field k] (G : ExpGrp E)
    (L1 L2 : List (E × k)) (n : E) :
    listEval G (listMul G L1 L2) n = listEval G (listMul G L2 L1) n := by
  induction L1 generalizing L2 with
  | nil =>
    induction L2 with
    | nil => rfl
    | cons q rest ih =>
      rw [listEval_mul_cons]
      simp only [listMul, List.flatMap_nil, listEval, mul_zero, zero_add] at ih ⊢
      exact ih
  | cons p rest ih =>
    rcases p with ⟨pa, pc⟩
    rw [listEval_mul_cons, ih L2]
    clear ih
    induction L2 with
    | nil =>
      simp only [listMul, List.flatMap_nil, listEval, mul_zero, zero_add]
    | cons q rest2 ih2 =>
      rcases q with ⟨qa, qc⟩
      rw [listEval_mul_cons, listEval_mul_cons]
      have hiff : pa = G.esub n qa ↔ qa = G.esub n pa := by
        rw [← G.eadd_eq_iff qa pa n, ← G.eadd_eq_iff pa qa n, G.eadd_comm]
      dsimp only [listEval]
      cases G.dec pa (G.esub n qa) with
      | isTrue ht =>
        cases G.dec qa (G.esub n pa) with
        | isTrue _ =>
          rw [mul_add, mul_add, ← ih2, mul_comm pc qc,
            add_assoc (qc * pc), add_assoc (qc * pc)]
          congr 1
          rw [← add_assoc (pc * listEval G rest2 (G.esub n pa)),
            add_comm (pc * listEval G rest2 (G.esub n pa)), add_assoc]
        | isFalse hf => exact absurd (hiff.mp ht) hf
      | isFalse hf =>
        cases G.dec qa (G.esub n pa) with
        | isTrue ht => exact absurd (hiff.mpr ht) hf
        | isFalse _ =>
          rw [← ih2, ← add_assoc, add_comm (pc * listEval G rest2 (G.esub n pa)), add_assoc]

private lemma listEval_mul_congr_right {k E : Type} [Field k] (G : ExpGrp E)
    (L1 L2 L2' : List (E × k)) (h : ∀ n, listEval G L2 n = listEval G L2' n) (n : E) :
    listEval G (listMul G L1 L2) n = listEval G (listMul G L1 L2') n := by
  induction L1 with
  | nil => rfl
  | cons p rest ih => rw [listEval_mul_cons, listEval_mul_cons, h, ih]

private lemma listEval_mul_congr_left {k E : Type} [Field k] (G : ExpGrp E)
    (L1 L1' L2 : List (E × k)) (h : ∀ n, listEval G L1 n = listEval G L1' n) (n : E) :
    listEval G (listMul G L1 L2) n = listEval G (listMul G L1' L2) n := by
  rw [listEval_mul_comm, listEval_mul_congr_right G L2 L1 L1' h, listEval_mul_comm]

private lemma listEval_mul_assoc {k E : Type} [Field k] (G : ExpGrp E)
    (L1 L2 L3 : List (E × k)) (n : E) :
    listEval G (listMul G (listMul G L1 L2) L3) n = listEval G (listMul G L1 (listMul G L2 L3)) n := by
  induction L1 generalizing L2 with
  | nil => rfl
  | cons p rest ih =>
    have hflat : listMul G (listMul G (p :: rest) L2) L3 =
        listMul G (L2.map fun q => (G.eadd p.1 q.1, p.2 * q.2)) L3 ++ listMul G (listMul G rest L2) L3 := by
      simp only [listMul, List.flatMap_cons, List.flatMap_append]
    rw [hflat, listEval_append, ih L2, listEval_mul_cons]
    congr 1
    clear ih hflat
    induction L2 with
    | nil => simp [listMul, listEval]
    | cons q rest2 ih2 =>
      rw [List.map_cons, listEval_mul_cons, listEval_mul_cons, mul_add, ih2, mul_assoc]
      congr 2
      have hsub : G.esub n (G.eadd p.1 q.1) = G.esub (G.esub n p.1) q.1 := by
        symm
        apply (G.eadd_eq_iff (G.eadd p.1 q.1) (G.esub (G.esub n p.1) q.1) n).mp
        rw [ExpGrp.esub, ExpGrp.esub, G.eadd_assoc p.1 q.1,
          G.eadd_comm q.1 (G.eadd (G.eadd n (G.eneg p.1)) (G.eneg q.1)),
          G.eadd_assoc (G.eadd n (G.eneg p.1)), G.eadd_left_neg, G.eadd_zero,
          G.eadd_comm p.1, G.eadd_assoc, G.eadd_left_neg, G.eadd_zero]
      rw [hsub]

private lemma listEval_mul_left_distrib {k E : Type} [Field k] (G : ExpGrp E)
    (L1 L2 L3 : List (E × k)) (n : E) :
    listEval G (listMul G L1 (L2 ++ L3)) n =
      listEval G (listMul G L1 L2) n + listEval G (listMul G L1 L3) n := by
  induction L1 with
  | nil => simp [listMul, listEval]
  | cons p rest ih =>
    rw [listEval_mul_cons, listEval_mul_cons, listEval_mul_cons, listEval_append, mul_add, ih]
    rw [add_assoc, ← add_assoc (p.2 * listEval G L3 (G.esub n p.1)),
      add_comm (p.2 * listEval G L3 (G.esub n p.1)), add_assoc, ← add_assoc]

/-- Purely constructive monoid algebra `k[E]` as a quotient of `List (E × k)`. -/
private def MonoidAlg (k : Type) [Field k] {E : Type} (G : ExpGrp E) : Type :=
  Quot (fun L1 L2 : List (E × k) => ∀ n : E, listEval G L1 n = listEval G L2 n)

private def maCoeff {k E : Type} [Field k] {G : ExpGrp E} (x : MonoidAlg k G) (n : E) : k :=
  Quot.lift (fun L => listEval G L n) (fun _ _ h => h n) x

private lemma maExt {k E : Type} [Field k] {G : ExpGrp E} {x y : MonoidAlg k G}
    (h : ∀ n, maCoeff x n = maCoeff y n) : x = y := by
  induction x using Quot.ind with
  | _ L1 =>
    induction y using Quot.ind with
    | _ L2 => exact Quot.sound h

private def maZero {k E : Type} [Field k] (G : ExpGrp E) : MonoidAlg k G := Quot.mk _ []
private def maMonomial {k E : Type} [Field k] (G : ExpGrp E) (e : E) (c : k) : MonoidAlg k G :=
  Quot.mk _ [(e, c)]
private def maOne {k E : Type} [Field k] (G : ExpGrp E) : MonoidAlg k G := maMonomial G G.e0 1

private def maAdd {k E : Type} [Field k] {G : ExpGrp E} (x y : MonoidAlg k G) : MonoidAlg k G :=
  Quot.lift (fun L1 => Quot.lift (fun L2 => Quot.mk _ (L1 ++ L2))
    (fun L2 L2' h => Quot.sound fun n => by rw [listEval_append, listEval_append, h]) y)
    (fun L1 L1' h => by
      induction y using Quot.ind with
      | _ L2 => exact Quot.sound fun n => by rw [listEval_append, listEval_append, h]) x

private def maNeg {k E : Type} [Field k] {G : ExpGrp E} : MonoidAlg k G → MonoidAlg k G :=
  Quot.lift (fun L => Quot.mk _ (L.map fun p => (p.1, -p.2)))
    (fun L1 L2 h => Quot.sound fun n => by rw [listEval_neg, listEval_neg, h])

private def maMul {k E : Type} [Field k] {G : ExpGrp E} (x y : MonoidAlg k G) : MonoidAlg k G :=
  Quot.lift (fun L1 => Quot.lift (fun L2 => Quot.mk _ (listMul G L1 L2))
    (fun L2 L2' h => Quot.sound fun n => listEval_mul_congr_right G L1 L2 L2' h n) y)
    (fun L1 L1' h => by
      induction y using Quot.ind with
      | _ L2 => exact Quot.sound fun n => listEval_mul_congr_left G L1 L1' L2 h n) x

private lemma maCoeff_zero {k E : Type} [Field k] (G : ExpGrp E) (n : E) :
    maCoeff (maZero (k := k) G) n = 0 := rfl

private lemma maCoeff_monomial {k E : Type} [Field k] (G : ExpGrp E) (e : E) (c : k) (n : E) :
    maCoeff (maMonomial G e c) n = match G.dec e n with | isTrue _ => c | isFalse _ => 0 := by
  change (match G.dec e n with | isTrue _ => c + 0 | isFalse _ => 0) = _
  cases G.dec e n with
  | isTrue _ => exact add_zero c
  | isFalse _ => rfl

private lemma maCoeff_add {k E : Type} [Field k] {G : ExpGrp E} (x y : MonoidAlg k G) (n : E) :
    maCoeff (maAdd x y) n = maCoeff x n + maCoeff y n := by
  induction x using Quot.ind with
  | _ L1 =>
    induction y using Quot.ind with
    | _ L2 => exact listEval_append G L1 L2 n

private lemma maCoeff_neg {k E : Type} [Field k] {G : ExpGrp E} (x : MonoidAlg k G) (n : E) :
    maCoeff (maNeg x) n = -maCoeff x n := by
  induction x using Quot.ind with
  | _ L => exact listEval_neg G L n

private lemma maCoeff_mul_monomial {k E : Type} [Field k] {G : ExpGrp E}
    (a : E) (c : k) (x : MonoidAlg k G) (n : E) :
    maCoeff (maMul (maMonomial G a c) x) n = c * maCoeff x (G.esub n a) := by
  induction x using Quot.ind with
  | _ L =>
    change listEval G (listMul G [(a, c)] L) n = c * listEval G L (G.esub n a)
    rw [listEval_mul_cons]
    simp [listMul, listEval]

private abbrev maCommRing (k : Type) [Field k] {E : Type} (G : ExpGrp E) : CommRing (MonoidAlg k G) :=
  mkCommRing (maZero G) (maOne G) maAdd maMul maNeg
    (fun a b c => maExt fun n => by simp only [maCoeff_add, add_assoc])
    (fun a => maExt fun n => by simp only [maCoeff_add, maCoeff_zero, zero_add])
    (fun a => maExt fun n => by simp only [maCoeff_add, maCoeff_zero, add_zero])
    (fun a => maExt fun n => by simp only [maCoeff_add, maCoeff_neg, maCoeff_zero, neg_add_cancel])
    (fun a b => maExt fun n => by simp only [maCoeff_add, add_comm])
    (fun a b c => by
      induction a using Quot.ind with | _ L1 =>
      induction b using Quot.ind with | _ L2 =>
      induction c using Quot.ind with | _ L3 =>
      exact Quot.sound fun n => listEval_mul_assoc G L1 L2 L3 n)
    (fun a => maExt fun n => by
      change maCoeff (maMul (maMonomial G G.e0 1) a) n = maCoeff a n
      rw [maCoeff_mul_monomial, one_mul]
      have h0 : G.esub n G.e0 = n := by
        symm; exact (G.eadd_eq_iff G.e0 n n).mp (G.ezero_add n)
      rw [h0])
    (fun a => by
      have hcomm : maMul a (maOne G) = maMul (maOne G) a := by
        induction a using Quot.ind with | _ L =>
        exact Quot.sound fun n => listEval_mul_comm G L [(G.e0, 1)] n
      rw [hcomm]
      exact maExt fun n => by
        change maCoeff (maMul (maMonomial G G.e0 1) a) n = maCoeff a n
        rw [maCoeff_mul_monomial, one_mul]
        have h0 : G.esub n G.e0 = n := by
          symm; exact (G.eadd_eq_iff G.e0 n n).mp (G.ezero_add n)
        rw [h0])
    (fun a b => by
      induction a using Quot.ind with | _ L1 =>
      induction b using Quot.ind with | _ L2 =>
      exact Quot.sound fun n => listEval_mul_comm G L1 L2 n)
    (fun a b c => by
      induction a using Quot.ind with | _ L1 =>
      induction b using Quot.ind with | _ L2 =>
      induction c using Quot.ind with | _ L3 =>
      exact Quot.sound fun n => by rw [listEval_append]; exact listEval_mul_left_distrib G L1 L2 L3 n)
    (fun a => maExt fun n => by
      induction a using Quot.ind with | _ L =>
      rfl)

/-- Filtering a list by `P : E → Bool` preserves `listEval` at all `n` with `P n = true`,
and vanishes at all `n` with `P n = false`. -/
private lemma listEval_filter {k E : Type} [Field k] (G : ExpGrp E)
    (P : E → Bool) (L : List (E × k)) (n : E) :
    listEval G (L.filter fun p => P p.1) n = if P n then listEval G L n else 0 := by
  induction L with
  | nil => simp [listEval]
  | cons p rest ih =>
    rcases p with ⟨e, c⟩
    rw [List.filter_cons]
    cases hPe : P e
    · simp only [Bool.false_eq_true, ↓reduceIte, listEval, ih]
      cases G.dec e n with
      | isTrue ht => subst ht; simp [hPe]
      | isFalse _ => rfl
    · simp only [↓reduceIte, listEval, ih]
      cases G.dec e n with
      | isTrue ht => subst ht; simp [hPe]
      | isFalse _ => rfl

/-- Support preservation under `maMul` for decidable predicates `P, Q, R : E → Bool`. -/
private lemma maCoeff_mul_support {k E : Type} [Field k] {G : ExpGrp E}
    {P Q R : E → Bool} (hPQR : ∀ a b, P a = true → Q b = true → R (G.eadd a b) = true)
    (x y : MonoidAlg k G)
    (hx : ∀ e, P e = false → maCoeff x e = 0)
    (hy : ∀ e, Q e = false → maCoeff y e = 0)
    (n : E) (hn : R n = false) :
    maCoeff (maMul x y) n = 0 := by
  induction x using Quot.ind with
  | _ L1 =>
    induction y using Quot.ind with
    | _ L2 =>
      have hfilt : ∀ m, listEval G L1 m = listEval G (L1.filter fun p => P p.1) m := by
        intro m
        rw [listEval_filter]
        cases hPm : P m
        · exact hx m hPm
        · rfl
      change listEval G (listMul G L1 L2) n = 0
      rw [listEval_mul_congr_left G L1 (L1.filter fun p => P p.1) L2 hfilt n]
      have hsub : ∀ L : List (E × k), (∀ p ∈ L, P p.1 = true) →
          listEval G (listMul G L L2) n = 0 := by
        intro L hL
        induction L with
        | nil => rfl
        | cons p rest ih =>
          rw [listEval_mul_cons]
          have hPp : P p.1 = true := hL p (by simp)
          have hQ : Q (G.esub n p.1) = false := by
            cases hq : Q (G.esub n p.1)
            · rfl
            · have hR := hPQR p.1 (G.esub n p.1) hPp hq
              have heq : G.eadd p.1 (G.esub n p.1) = n := (G.eadd_eq_iff p.1 _ n).mpr rfl
              rw [heq, hn] at hR
              exact Bool.noConfusion hR
          have hy0 : listEval G L2 (G.esub n p.1) = 0 := hy (G.esub n p.1) hQ
          rw [hy0, mul_zero, zero_add]
          exact ih fun q hq => hL q (by simp [hq])
      exact hsub (L1.filter fun p => P p.1) fun p hp => (List.mem_filter.mp hp).2

/-- Subring of `MonoidAlg k G` supported on `P : E → Bool`. -/
private def SubMonoidRing (k : Type) [Field k] {E : Type} (G : ExpGrp E) (P : E → Bool) : Type :=
  { x : MonoidAlg k G // ∀ e, P e = false → maCoeff x e = 0 }

private abbrev subMonoidCommRing (k : Type) [Field k] {E : Type} (G : ExpGrp E) (P : E → Bool)
    (h0 : P G.e0 = true) (hadd : ∀ a b, P a = true → P b = true → P (G.eadd a b) = true) :
    CommRing (SubMonoidRing k G P) :=
  letI : CommRing (MonoidAlg k G) := maCommRing k G
  mkCommRing
    ⟨maZero G, fun _ _ => rfl⟩
    ⟨maOne G, fun e he => by
      change maCoeff (maMonomial G G.e0 1) e = 0
      rw [maCoeff_monomial]
      cases G.dec G.e0 e with
      | isTrue ht => subst ht; rw [h0] at he; exact Bool.noConfusion he
      | isFalse _ => rfl⟩
    (fun x y => ⟨maAdd x.1 y.1, fun e he => by rw [maCoeff_add, x.2 e he, y.2 e he, add_zero]⟩)
    (fun x y => ⟨maMul x.1 y.1, fun e he => maCoeff_mul_support hadd x.1 y.1 x.2 y.2 e he⟩)
    (fun x => ⟨maNeg x.1, fun e he => by rw [maCoeff_neg, x.2 e he, neg_zero]⟩)
    (fun a b c => Subtype.ext (add_assoc a.1 b.1 c.1))
    (fun a => Subtype.ext (zero_add a.1))
    (fun a => Subtype.ext (add_zero a.1))
    (fun a => Subtype.ext (neg_add_cancel a.1))
    (fun a b => Subtype.ext (add_comm a.1 b.1))
    (fun a b c => Subtype.ext (mul_assoc a.1 b.1 c.1))
    (fun a => Subtype.ext (one_mul a.1))
    (fun a => Subtype.ext (mul_one a.1))
    (fun a b => Subtype.ext (mul_comm a.1 b.1))
    (fun a b c => Subtype.ext (left_distrib a.1 b.1 c.1))
    (fun a => Subtype.ext (zero_mul a.1))

/-- Inclusion ring map `SubMonoidRing k G P → SubMonoidRing k G Q` when `P ≤ Q`. -/
private def subMonoidRingIncl {k E : Type} [Field k] (G : ExpGrp E)
    {P Q : E → Bool}
    (hP0 : P G.e0 = true) (hPadd : ∀ a b, P a = true → P b = true → P (G.eadd a b) = true)
    (hQ0 : Q G.e0 = true) (hQadd : ∀ a b, Q a = true → Q b = true → Q (G.eadd a b) = true)
    (hPQ : ∀ e, P e = true → Q e = true) :
    @RingMap (SubMonoidRing k G P) (SubMonoidRing k G Q)
      (subMonoidCommRing k G P hP0 hPadd) (subMonoidCommRing k G Q hQ0 hQadd) :=
  letI := subMonoidCommRing k G P hP0 hPadd
  letI := subMonoidCommRing k G Q hQ0 hQadd
  { toFun := fun x => ⟨x.1, fun e he => x.2 e (by
      cases hp : P e
      · rfl
      · have hq := hPQ e hp; rw [hq] at he; exact Bool.noConfusion he)⟩
    map_zero := rfl
    map_one := rfl
    map_add := fun _ _ => rfl
    map_mul := fun _ _ => rfl }

/-- Scalar algebra map `k → SubMonoidRing k G P`. -/
private def subMonoidAlgMap (k : Type) [Field k] {E : Type} (G : ExpGrp E) (P : E → Bool)
    (h0 : P G.e0 = true) (hadd : ∀ a b, P a = true → P b = true → P (G.eadd a b) = true) :
    @RingMap k (SubMonoidRing k G P) _ (subMonoidCommRing k G P h0 hadd) :=
  letI := subMonoidCommRing k G P h0 hadd
  { toFun := fun c => ⟨maMonomial G G.e0 c, fun e he => by
      rw [maCoeff_monomial]
      cases G.dec G.e0 e with
      | isTrue ht => subst ht; rw [h0] at he; exact Bool.noConfusion he
      | isFalse _ => rfl⟩
    map_zero := Subtype.ext (maExt fun n => by
      rw [maCoeff_monomial]; cases G.dec G.e0 n <;> rfl)
    map_one := rfl
    map_add := fun c1 c2 => Subtype.ext (maExt fun n => by
      change maCoeff (maMonomial G G.e0 (c1 + c2)) n =
        maCoeff (maAdd (maMonomial G G.e0 c1) (maMonomial G G.e0 c2)) n
      rw [maCoeff_add, maCoeff_monomial, maCoeff_monomial, maCoeff_monomial]
      cases G.dec G.e0 n with
      | isTrue _ => rfl
      | isFalse _ => exact (add_zero 0).symm)
    map_mul := fun c1 c2 => Subtype.ext (maExt fun n => by
      change maCoeff (maMonomial G G.e0 (c1 * c2)) n =
        maCoeff (maMul (maMonomial G G.e0 c1) (maMonomial G G.e0 c2)) n
      rw [maCoeff_mul_monomial, maCoeff_monomial, maCoeff_monomial]
      have hsub : G.esub n G.e0 = n := by
        symm; exact (G.eadd_eq_iff G.e0 n n).mp (G.ezero_add n)
      rw [hsub]
      cases G.dec G.e0 n with
      | isTrue _ => rfl
      | isFalse _ => exact (mul_zero c1).symm) }

/-- A `SubMonoidMod` supported on `Q : E → Bool` as a `RingMod` over `SubMonoidRing k G P`. -/
private def subMonoidMod (k : Type) [Field k] {E : Type} (G : ExpGrp E)
    (P Q : E → Bool)
    (hP0 : P G.e0 = true) (hPadd : ∀ a b, P a = true → P b = true → P (G.eadd a b) = true)
    (hPQ : ∀ a b, P a = true → Q b = true → Q (G.eadd a b) = true) :
    @RingMod (SubMonoidRing k G P) (subMonoidCommRing k G P hP0 hPadd) :=
  letI : CommRing (MonoidAlg k G) := maCommRing k G
  letI := subMonoidCommRing k G P hP0 hPadd
  { Carrier := { x : MonoidAlg k G // ∀ e, Q e = false → maCoeff x e = 0 }
    zero := ⟨maZero G, fun _ _ => rfl⟩
    add := fun x y => ⟨maAdd x.1 y.1, fun e he => by rw [maCoeff_add, x.2 e he, y.2 e he, add_zero]⟩
    neg := fun x => ⟨maNeg x.1, fun e he => by rw [maCoeff_neg, x.2 e he, neg_zero]⟩
    smul := fun r x => ⟨maMul r.1 x.1, fun e he => maCoeff_mul_support hPQ r.1 x.1 r.2 x.2 e he⟩
    add_assoc := fun a b c => Subtype.ext (add_assoc a.1 b.1 c.1)
    zero_add := fun a => Subtype.ext (zero_add a.1)
    add_zero := fun a => Subtype.ext (add_zero a.1)
    add_left_neg := fun a => Subtype.ext (neg_add_cancel a.1)
    add_comm := fun a b => Subtype.ext (add_comm a.1 b.1)
    smul_add := fun r x y => Subtype.ext (left_distrib r.1 x.1 y.1)
    add_smul := fun r s x => Subtype.ext (right_distrib r.1 s.1 x.1)
    mul_smul := fun r s x => Subtype.ext (mul_assoc r.1 s.1 x.1)
    one_smul := fun x => Subtype.ext (one_mul x.1) }

/-- A `subMonoidMod` whose support `Q` is a shift `Q e = P (e - s)` is free of rank 1! -/
private lemma subMonoidMod_isFreeRank1 {k E : Type} [Field k] (G : ExpGrp E)
    (P Q : E → Bool)
    (hP0 : P G.e0 = true) (hPadd : ∀ a b, P a = true → P b = true → P (G.eadd a b) = true)
    (hPQ : ∀ a b, P a = true → Q b = true → Q (G.eadd a b) = true)
    (s : E) (hShift : ∀ e, Q e = P (G.esub e s)) :
    @RingMod.IsFreeFiniteRank (SubMonoidRing k G P) (subMonoidCommRing k G P hP0 hPadd)
      (subMonoidMod k G P Q hP0 hPadd hPQ) := by
  let _ : CommRing (MonoidAlg k G) := maCommRing k G
  let _ : CommRing (SubMonoidRing k G P) := subMonoidCommRing k G P hP0 hPadd
  let ms : MonoidAlg k G := maMonomial G s 1
  let mns : MonoidAlg k G := maMonomial G (G.eneg s) 1
  have hmul_inv : maMul ms mns = maOne G := maExt fun n => by
    change maCoeff (maMul (maMonomial G s 1) (maMonomial G (G.eneg s) 1)) n =
      maCoeff (maMonomial G G.e0 1) n
    rw [maCoeff_mul_monomial, maCoeff_monomial, maCoeff_monomial, one_mul]
    have hiff : G.eneg s = G.esub n s ↔ G.e0 = n := by
      rw [← G.eadd_eq_iff s (G.eneg s) n, G.eadd_comm s (G.eneg s), G.eadd_left_neg]
    cases h1 : G.dec (G.eneg s) (G.esub n s) with
    | isTrue ht =>
      cases h2 : G.dec G.e0 n with
      | isTrue _ => rfl
      | isFalse hf => exact absurd (hiff.mp ht) hf
    | isFalse hf =>
      cases h2 : G.dec G.e0 n with
      | isTrue ht => exact absurd (hiff.mpr ht) hf
      | isFalse _ => rfl
  have hmul_inv' : maMul mns ms = maOne G := by
    change mns * ms = 1
    rw [mul_comm]; exact hmul_inv
  have hneg_sub : ∀ e, G.esub e (G.eneg s) = G.eadd e s := fun e => by
    symm
    apply (G.eadd_eq_iff (G.eneg s) _ e).mp
    rw [G.eadd_comm e s, ← G.eadd_assoc, G.eadd_left_neg, G.ezero_add]
  let f : RLin (subMonoidMod k G P Q hP0 hPadd hPQ) (freeMod (SubMonoidRing k G P) 1) := {
    toFun := fun x _ => ⟨maMul mns x.1, fun e he => by
      change maCoeff (maMul (maMonomial G (G.eneg s) 1) x.1) e = 0
      rw [maCoeff_mul_monomial, one_mul, hneg_sub]
      apply x.2
      rw [hShift]
      have hsub : G.esub (G.eadd e s) s = e := by
        symm; exact (G.eadd_eq_iff s e (G.eadd e s)).mp (G.eadd_comm s e)
      rw [hsub]; exact he⟩
    map_add := fun x y => funext fun _ => Subtype.ext (left_distrib mns x.1 y.1)
    map_smul := fun r x => funext fun _ => Subtype.ext (by
      change mns * (r.1 * x.1) = r.1 * (mns * x.1)
      rw [← mul_assoc, mul_comm mns r.1, mul_assoc])
  }
  let g : RLin (freeMod (SubMonoidRing k G P) 1) (subMonoidMod k G P Q hP0 hPadd hPQ) := {
    toFun := fun y => ⟨maMul ms (y 0).1, fun e he => by
      change maCoeff (maMul (maMonomial G s 1) (y 0).1) e = 0
      rw [maCoeff_mul_monomial, one_mul]
      apply (y 0).2
      rw [← hShift]; exact he⟩
    map_add := fun y1 y2 => Subtype.ext (left_distrib ms (y1 0).1 (y2 0).1)
    map_smul := fun r y => Subtype.ext (by
      change ms * (r.1 * (y 0).1) = r.1 * (ms * (y 0).1)
      rw [← mul_assoc, mul_comm ms r.1, mul_assoc])
  }
  refine ⟨1, f, g, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    change ms * (mns * x.1) = x.1
    rw [← mul_assoc, show ms * mns = 1 from hmul_inv, one_mul]
  · intro y
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    apply Subtype.ext
    change mns * (ms * (y 0).1) = (y 0).1
    rw [← mul_assoc, show mns * ms = 1 from hmul_inv', one_mul]

/-- The zero `RingMod R` (free of rank 0). -/
private lemma k_zero_ne_one {k : Type} [Field k] : (0 : k) ≠ 1 := by
  intro h
  rcases exists_pair_ne k with ⟨a, b, hab⟩
  apply hab
  have ha : a = 0 := by rw [← mul_one a, ← h, mul_zero]
  have hb : b = 0 := by rw [← mul_one b, ← h, mul_zero]
  rw [ha, hb]

private abbrev zeroMod (R : Type) [CommRing R] : RingMod R where
  Carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  smul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_left_neg := fun _ => rfl
  add_comm := fun _ _ => rfl
  smul_add := fun _ _ _ => rfl
  add_smul := fun _ _ _ => rfl
  mul_smul := fun _ _ _ => rfl
  one_smul := fun _ => rfl

private lemma zeroMod_isFree (R : Type) [CommRing R] : (zeroMod R).IsFreeFiniteRank :=
  ⟨0,
   ⟨fun _ i => Fin.elim0 i, fun _ _ => funext fun i => Fin.elim0 i, fun _ _ => funext fun i => Fin.elim0 i⟩,
   ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩,
   fun _ => rfl, fun _ => funext fun i => Fin.elim0 i⟩

/-- Direct sum of two `RingMod R`s. -/
private def prodMod {R : Type} [CommRing R] (M N : RingMod R) : RingMod R where
  Carrier := M.Carrier × N.Carrier
  zero := (M.zero, N.zero)
  add := fun a b => (M.add a.1 b.1, N.add a.2 b.2)
  neg := fun a => (M.neg a.1, N.neg a.2)
  smul := fun r a => (M.smul r a.1, N.smul r a.2)
  add_assoc := fun _ _ _ => Prod.ext (M.add_assoc _ _ _) (N.add_assoc _ _ _)
  zero_add := fun ⟨a, b⟩ => Prod.ext (M.zero_add a) (N.zero_add b)
  add_zero := fun ⟨a, b⟩ => Prod.ext (M.add_zero a) (N.add_zero b)
  add_left_neg := fun _ => Prod.ext (M.add_left_neg _) (N.add_left_neg _)
  add_comm := fun _ _ => Prod.ext (M.add_comm _ _) (N.add_comm _ _)
  smul_add := fun _ _ _ => Prod.ext (M.smul_add _ _ _) (N.smul_add _ _ _)
  add_smul := fun _ _ _ => Prod.ext (M.add_smul _ _ _) (N.add_smul _ _ _)
  mul_smul := fun _ _ _ => Prod.ext (M.mul_smul _ _ _) (N.mul_smul _ _ _)
  one_smul := fun ⟨a, b⟩ => Prod.ext (M.one_smul a) (N.one_smul b)

private lemma prodMod_isFree {R : Type} [CommRing R] {M N : RingMod R}
    (hM : M.IsFreeFiniteRank) (hN : N.IsFreeFiniteRank) : (prodMod M N).IsFreeFiniteRank := by
  rcases hM with ⟨r1, f1, g1, hgf1, hfg1⟩
  rcases hN with ⟨r2, f2, g2, hgf2, hfg2⟩
  refine ⟨r1 + r2,
    { toFun := fun x i => if h : i.val < r1 then f1.toFun x.1 ⟨i.val, h⟩
        else f2.toFun x.2 ⟨i.val - r1, by omega⟩
      map_add := fun x y => funext fun i => by
        change (if h : i.val < r1 then f1.toFun (M.add x.1 y.1) ⟨i.val, h⟩
          else f2.toFun (N.add x.2 y.2) ⟨i.val - r1, by omega⟩) =
          (if h : i.val < r1 then f1.toFun x.1 ⟨i.val, h⟩ else f2.toFun x.2 ⟨i.val - r1, by omega⟩) +
          (if h : i.val < r1 then f1.toFun y.1 ⟨i.val, h⟩ else f2.toFun y.2 ⟨i.val - r1, by omega⟩)
        by_cases h : i.val < r1
        · simp only [h, ↓reduceDIte]
          exact congrFun (f1.map_add x.1 y.1) ⟨i.val, h⟩
        · simp only [h, ↓reduceDIte]
          exact congrFun (f2.map_add x.2 y.2) ⟨i.val - r1, by omega⟩
      map_smul := fun r x => funext fun i => by
        change (if h : i.val < r1 then f1.toFun (M.smul r x.1) ⟨i.val, h⟩
          else f2.toFun (N.smul r x.2) ⟨i.val - r1, by omega⟩) =
          r * (if h : i.val < r1 then f1.toFun x.1 ⟨i.val, h⟩ else f2.toFun x.2 ⟨i.val - r1, by omega⟩)
        by_cases h : i.val < r1
        · simp only [h, ↓reduceDIte]
          exact congrFun (f1.map_smul r x.1) ⟨i.val, h⟩
        · simp only [h, ↓reduceDIte]
          exact congrFun (f2.map_smul r x.2) ⟨i.val - r1, by omega⟩ },
    { toFun := fun y => (g1.toFun (fun i => y ⟨i.val, by omega⟩),
        g2.toFun (fun j => y ⟨r1 + j.val, by omega⟩))
      map_add := fun y1 y2 => Prod.ext (g1.map_add _ _) (g2.map_add _ _)
      map_smul := fun r y => Prod.ext (g1.map_smul _ _) (g2.map_smul _ _) },
    ?_, ?_⟩
  · intro ⟨x1, x2⟩
    refine Prod.ext ?_ ?_
    · have h1 : (fun i : Fin r1 => if h : i.val < r1 then f1.toFun x1 ⟨i.val, h⟩
          else f2.toFun x2 ⟨i.val - r1, by omega⟩) = f1.toFun x1 :=
        funext fun i => by simp [i.isLt]
      dsimp only; rw [h1, hgf1]
    · have h2 : (fun j : Fin r2 => if h : r1 + j.val < r1 then f1.toFun x1 ⟨r1 + j.val, h⟩
          else f2.toFun x2 ⟨r1 + j.val - r1, by omega⟩) = f2.toFun x2 :=
        funext fun j => by
          have hlt : ¬ (r1 + j.val < r1) := by omega
          simp only [hlt, ↓reduceDIte]
          exact congrArg (f2.toFun x2) (Fin.ext (by dsimp only; omega))
      dsimp only; rw [h2, hgf2]
  · intro y
    funext i
    dsimp only
    by_cases h : i.val < r1
    · simp only [h, ↓reduceDIte]
      exact congrFun (hfg1 (fun j => y ⟨j.val, by omega⟩)) ⟨i.val, h⟩
    · simp only [h, ↓reduceDIte]
      rw [congrFun (hfg2 (fun j => y ⟨r1 + j.val, by omega⟩)) ⟨i.val - r1, by omega⟩]
      exact congrArg y (Fin.ext (by dsimp only; omega))

/-- Multiplication by `maMonomial G s c` as an `RLin` between `subMonoidMod`s. -/
private def subMonoidShift {k E : Type} [Field k] (G : ExpGrp E)
    {P Q1 Q2 : E → Bool}
    (hP0 : P G.e0 = true) (hPadd : ∀ a b, P a = true → P b = true → P (G.eadd a b) = true)
    (hPQ1 : ∀ a b, P a = true → Q1 b = true → Q1 (G.eadd a b) = true)
    (hPQ2 : ∀ a b, P a = true → Q2 b = true → Q2 (G.eadd a b) = true)
    (s : E) (c : k) (hShift : ∀ e, Q2 e = false → Q1 (G.esub e s) = false) :
    @RLin (SubMonoidRing k G P) (subMonoidCommRing k G P hP0 hPadd)
      (subMonoidMod k G P Q1 hP0 hPadd hPQ1) (subMonoidMod k G P Q2 hP0 hPadd hPQ2) :=
  letI : CommRing (MonoidAlg k G) := maCommRing k G
  letI := subMonoidCommRing k G P hP0 hPadd
  { toFun := fun x => ⟨maMul (maMonomial G s c) x.1, fun e he => by
      rw [maCoeff_mul_monomial, x.2 (G.esub e s) (hShift e he), mul_zero]⟩
    map_add := fun x y => Subtype.ext (left_distrib (maMonomial G s c) x.1 y.1)
    map_smul := fun r x => Subtype.ext (by
      change maMonomial G s c * (r.1 * x.1) = r.1 * (maMonomial G s c * x.1)
      rw [← mul_assoc, mul_comm (maMonomial G s c) r.1, mul_assoc]) }

/-! ## Section 5: `ℙ¹_k`, Euler Complex, and Proofs of Parts (1a) and (2b) -/

private def p1P0 (n : Int) : Bool := decide (0 ≤ n)
private def p1P1 (n : Int) : Bool := decide (n ≤ 0)
private def p1P01 (_ : Int) : Bool := true

private lemma p1P0_zero : p1P0 0 = true := by decide
private lemma p1P0_add (a b : Int) (ha : p1P0 a = true) (hb : p1P0 b = true) :
    p1P0 (a + b) = true := by
  simp only [p1P0, decide_eq_true_eq] at ha hb ⊢; omega
private lemma p1P1_zero : p1P1 0 = true := by decide
private lemma p1P1_add (a b : Int) (ha : p1P1 a = true) (hb : p1P1 b = true) :
    p1P1 (a + b) = true := by
  simp only [p1P1, decide_eq_true_eq] at ha hb ⊢; omega
private lemma p1P01_zero : p1P01 0 = true := rfl
private lemma p1P01_add (a b : Int) (_ : p1P01 a = true) (_ : p1P01 b = true) :
    p1P01 (a + b) = true := rfl

/-- The standard 2-open affine cover `ℙ¹_k = U₀ ∪ U₁`. -/
private def P1Cover (k : Type) [Field k] : RingedCover2 k where
  R0 := SubMonoidRing k expInt p1P0
  R1 := SubMonoidRing k expInt p1P1
  R01 := SubMonoidRing k expInt p1P01
  inst0 := subMonoidCommRing k expInt p1P0 p1P0_zero p1P0_add
  inst1 := subMonoidCommRing k expInt p1P1 p1P1_zero p1P1_add
  inst01 := subMonoidCommRing k expInt p1P01 p1P01_zero p1P01_add
  alg0 := subMonoidAlgMap k expInt p1P0 p1P0_zero p1P0_add
  alg1 := subMonoidAlgMap k expInt p1P1 p1P1_zero p1P1_add
  alg01 := subMonoidAlgMap k expInt p1P01 p1P01_zero p1P01_add
  res0 := subMonoidRingIncl expInt p1P0_zero p1P0_add p1P01_zero p1P01_add (fun _ _ => rfl)
  res1 := subMonoidRingIncl expInt p1P1_zero p1P1_add p1P01_zero p1P01_add (fun _ _ => rfl)
  alg_res0 := fun _ => rfl
  alg_res1 := fun _ => rfl

private def p1O1Pred (m : Int) (n : Int) : Bool := decide (n ≤ m)

private lemma p1O1_mul (m : Int) (a b : Int) (ha : p1P1 a = true) (hb : p1O1Pred m b = true) :
    p1O1Pred m (a + b) = true := by
  simp only [p1P1, p1O1Pred, decide_eq_true_eq] at ha hb ⊢; omega

/-- The line bundle `𝒪(m)` on `ℙ¹_k` on each of `U₀, U₁, U₀₁`. -/
private def p1O_U0 (k : Type) [Field k] : RingMod (P1Cover k).R0 :=
  subMonoidMod k expInt p1P0 p1P0 p1P0_zero p1P0_add p1P0_add

private def p1O_U1 (k : Type) [Field k] (m : Int) : RingMod (P1Cover k).R1 :=
  subMonoidMod k expInt p1P1 (p1O1Pred m) p1P1_zero p1P1_add (p1O1_mul m)

private def p1O_U01 (k : Type) [Field k] : RingMod (P1Cover k).R01 :=
  subMonoidMod k expInt p1P01 p1P01 p1P01_zero p1P01_add p1P01_add

private lemma p1O_U0_free (k : Type) [Field k] : (p1O_U0 k).IsFreeFiniteRank :=
  subMonoidMod_isFreeRank1 expInt p1P0 p1P0 p1P0_zero p1P0_add p1P0_add 0 (fun e => by
    simp [p1P0, ExpGrp.esub, expInt])

private lemma p1O_U1_free (k : Type) [Field k] (m : Int) : (p1O_U1 k m).IsFreeFiniteRank :=
  subMonoidMod_isFreeRank1 expInt p1P1 (p1O1Pred m) p1P1_zero p1P1_add (p1O1_mul m) m (fun e => by
    change decide (e ≤ m) = decide (e + -m ≤ 0)
    simp only [decide_eq_decide]; omega)

private lemma p1O_U01_free (k : Type) [Field k] : (p1O_U01 k).IsFreeFiniteRank :=
  subMonoidMod_isFreeRank1 expInt p1P01 p1P01 p1P01_zero p1P01_add p1P01_add 0 (fun _ => rfl)

/-- Helper: build a 2-term complex `[M_{-1} --d--> M_0]` concentrated in degrees `-1, 0`. -/
private def twoTermComplex {R : Type} [CommRing R] (Mneg1 M0 : RingMod R) (diff : RLin Mneg1 M0) :
    Complex R where
  obj := fun n => if n = -1 then Mneg1 else if n = 0 then M0 else zeroMod R
  d := fun n =>
    if h : n = -1 then by subst h; exact diff
    else
      { toFun := fun _ => (if n + 1 = -1 then Mneg1 else if n + 1 = 0 then M0 else zeroMod R).zero
        map_add := fun _ _ => ((if n + 1 = -1 then Mneg1 else if n + 1 = 0 then M0 else zeroMod R).zero_add _).symm
        map_smul := fun r _ => (rm_smul_zero _ r).symm }
  d_sq := fun n _ => by
    by_cases h : n = -1
    · subst h; rfl
    · by_cases h2 : n + 1 = -1
      · have h5 : n = -2 := by omega
        subst h5
        exact rlin_map_zero diff
      · simp only [h, h2, ↓reduceDIte]

private lemma twoTermComplex_subsingleton {R : Type} [CommRing R]
    {Mneg1 M0 : RingMod R} {diff : RLin Mneg1 M0} {n : Int}
    (h1 : n ≠ -1) (h0 : n ≠ 0) (x y : ((twoTermComplex Mneg1 M0 diff).obj n).Carrier) : x = y := by
  have hobj : (twoTermComplex Mneg1 M0 diff).obj n = zeroMod R := by
    dsimp only [twoTermComplex]; rw [if_neg h1, if_neg h0]
  revert x y; rw [hobj]; intro x y; cases x; cases y; rfl

private lemma twoTermComplex_isBoundedFree {R : Type} [CommRing R]
    {Mneg1 M0 : RingMod R} (diff : RLin Mneg1 M0)
    (h1 : Mneg1.IsFreeFiniteRank) (h0 : M0.IsFreeFiniteRank) :
    (twoTermComplex Mneg1 M0 diff).IsBoundedFree := by
  refine ⟨⟨-1, 0, fun n hn x => ?_⟩, fun n => ?_⟩
  · have hne1 : n ≠ -1 := by omega
    have hne0 : n ≠ 0 := by omega
    exact twoTermComplex_subsingleton hne1 hne0 _ _
  · dsimp only [twoTermComplex]
    by_cases h1' : n = -1
    · simp only [h1', ↓reduceIte]; exact h1
    · by_cases h0' : n = 0
      · simp only [h0', ↓reduceIte]; exact h0
      · simp only [h1', h0', ↓reduceIte]; exact zeroMod_isFree R

/-- Build a 1-term complex `M[1]` concentrated in degree `-1`. -/

private def shift1Complex {R : Type} [CommRing R] (M : RingMod R) : Complex R :=
  twoTermComplex M (zeroMod R) ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩

private lemma shift1Complex_subsingleton {R : Type} [CommRing R]
    {M : RingMod R} {n : Int} (h1 : n ≠ -1)
    (x y : ((shift1Complex M).obj n).Carrier) : x = y := by
  by_cases h0 : n = 0
  · subst h0; cases x; cases y; rfl
  · exact twoTermComplex_subsingleton h1 h0 x y

/-- Euler differential `d⁻¹(c) = (-t·c, c)` on `U₀, U₁, U₀₁`. -/
private def eulerDiff0 (k : Type) [Field k] : RLin (p1O_U0 k) (prodMod (p1O_U0 k) (p1O_U0 k)) :=
  let s : RLin (p1O_U0 k) (p1O_U0 k) :=
    subMonoidShift expInt p1P0_zero p1P0_add p1P0_add p1P0_add (1 : Int) (-1 : k) (fun e he => by
      change decide (0 ≤ e + -1) = false
      simp only [p1P0, decide_eq_false_iff_not] at he ⊢; omega)
  { toFun := fun c => (s.toFun c, c)
    map_add := fun x y => Prod.ext (s.map_add x y) rfl
    map_smul := fun r x => Prod.ext (s.map_smul r x) rfl }

private def eulerDiff1 (k : Type) [Field k] :
    RLin (p1O_U1 k (-2)) (prodMod (p1O_U1 k (-1)) (p1O_U1 k (-1))) :=
  let s1 : RLin (p1O_U1 k (-2)) (p1O_U1 k (-1)) :=
    subMonoidShift expInt p1P1_zero p1P1_add (p1O1_mul (-2)) (p1O1_mul (-1)) (1 : Int) (-1 : k)
      (fun e he => by
        change decide (e + -1 ≤ -2) = false
        simp only [p1O1Pred, decide_eq_false_iff_not] at he ⊢; omega)
  let s2 : RLin (p1O_U1 k (-2)) (p1O_U1 k (-1)) :=
    subMonoidShift expInt p1P1_zero p1P1_add (p1O1_mul (-2)) (p1O1_mul (-1)) (0 : Int) (1 : k)
      (fun e he => by
        change decide (e + -0 ≤ -2) = false
        simp only [p1O1Pred, decide_eq_false_iff_not] at he ⊢; omega)
  { toFun := fun c => (s1.toFun c, s2.toFun c)
    map_add := fun x y => Prod.ext (s1.map_add x y) (s2.map_add x y)
    map_smul := fun r x => Prod.ext (s1.map_smul r x) (s2.map_smul r x) }

private def eulerDiff01 (k : Type) [Field k] : RLin (p1O_U01 k) (prodMod (p1O_U01 k) (p1O_U01 k)) :=
  let s : RLin (p1O_U01 k) (p1O_U01 k) :=
    subMonoidShift expInt p1P01_zero p1P01_add p1P01_add p1P01_add (1 : Int) (-1 : k) (fun _ h => h)
  { toFun := fun c => (s.toFun c, c)
    map_add := fun x y => Prod.ext (s.map_add x y) rfl
    map_smul := fun r x => Prod.ext (s.map_smul r x) rfl }

private lemma maMul_one_monomial {k E : Type} [Field k] (G : ExpGrp E) (x : MonoidAlg k G) :
    maMul (maMonomial G G.e0 1) x = x :=
  letI : CommRing (MonoidAlg k G) := maCommRing k G
  one_mul x

/-- Helper: build a `SemiChainMap` between `twoTermComplex`es from maps in degrees `-1` and `0`. -/
private def twoTermSemiMap {R S : Type} [CommRing R] [CommRing S] {ρ : RingMap R S}
    {Mneg1 M0 : RingMod R} {dM : RLin Mneg1 M0}
    {Nneg1 N0 : RingMod S} {dN : RLin Nneg1 N0}
    (fneg1 : SemiLin ρ Mneg1 Nneg1) (f0 : SemiLin ρ M0 N0)
    (hcomm : ∀ x, dN.toFun (fneg1.toFun x) = f0.toFun (dM.toFun x)) :
    SemiChainMap ρ (twoTermComplex Mneg1 M0 dM) (twoTermComplex Nneg1 N0 dN) where
  f := fun n =>
    if h1 : n = -1 then by subst h1; exact fneg1
    else if h0 : n = 0 then by subst h0; exact f0
    else by
      dsimp only [twoTermComplex]
      simp only [h1, h0, ↓reduceIte]
      exact ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
  comm := fun n x => by
    by_cases h1 : n = -1
    · subst h1; exact hcomm x
    · by_cases h0 : n = 0
      · subst h0; rfl
      · by_cases h2 : n + 1 = -1
        · have hn : n = -2 := by omega
          subst hn
          exact (semilin_map_zero fneg1).symm
        · have h3 : n + 1 ≠ 0 := by omega
          exact twoTermComplex_subsingleton h2 h3 _ _

/-- Helper: build a `ChainMap` between `twoTermComplex`es from maps in degrees `-1` and `0`. -/
private def twoTermChainMap {R : Type} [CommRing R]
    {Mneg1 M0 : RingMod R} {dM : RLin Mneg1 M0}
    {Nneg1 N0 : RingMod R} {dN : RLin Nneg1 N0}
    (fneg1 : RLin Mneg1 Nneg1) (f0 : RLin M0 N0)
    (hcomm : ∀ x, dN.toFun (fneg1.toFun x) = f0.toFun (dM.toFun x)) :
    ChainMap (twoTermComplex Mneg1 M0 dM) (twoTermComplex Nneg1 N0 dN) where
  f := fun n =>
    if h1 : n = -1 then by subst h1; exact fneg1
    else if h0 : n = 0 then by subst h0; exact f0
    else by
      dsimp only [twoTermComplex]
      simp only [h1, h0, ↓reduceIte]
      exact ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
  comm := fun n x => by
    by_cases h1 : n = -1
    · subst h1; exact hcomm x
    · by_cases h0 : n = 0
      · subst h0; rfl
      · by_cases h2 : n + 1 = -1
        · have hn : n = -2 := by omega
          subst hn
          exact (rlin_map_zero fneg1).symm
        · have h3 : n + 1 ≠ 0 := by omega
          exact twoTermComplex_subsingleton h2 h3 _ _

/-- The Euler complex `E = [𝒪(-2) → 𝒪(-1) ⊕ 𝒪(-1)]` on `ℙ¹_k`. -/
private def p1Euler (k : Type) [Field k] : Cover2Complex (P1Cover k) where
  U0 := twoTermComplex (p1O_U0 k) (prodMod (p1O_U0 k) (p1O_U0 k)) (eulerDiff0 k)
  U1 := twoTermComplex (p1O_U1 k (-2)) (prodMod (p1O_U1 k (-1)) (p1O_U1 k (-1))) (eulerDiff1 k)
  U01 := twoTermComplex (p1O_U01 k) (prodMod (p1O_U01 k) (p1O_U01 k)) (eulerDiff01 k)
  r0 := twoTermSemiMap
    ⟨fun x => ⟨x.1, fun _ h => Bool.noConfusion h⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨fun x => (⟨x.1.1, fun _ h => Bool.noConfusion h⟩, ⟨x.2.1, fun _ h => Bool.noConfusion h⟩),
      fun _ _ => rfl, fun _ _ => rfl⟩
    (fun _ => rfl)
  r1 := twoTermSemiMap
    ⟨fun x => ⟨x.1, fun _ h => Bool.noConfusion h⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨fun x => (⟨x.1.1, fun _ h => Bool.noConfusion h⟩, ⟨x.2.1, fun _ h => Bool.noConfusion h⟩),
      fun _ _ => rfl, fun _ _ => rfl⟩
    (fun c => Prod.ext rfl (Subtype.ext (maMul_one_monomial expInt c.1).symm))

/-- The shifted line bundle `F = 𝒪(-2)[1]` on `ℙ¹_k`. -/
private def p1F (k : Type) [Field k] : Cover2Complex (P1Cover k) where
  U0 := shift1Complex (p1O_U0 k)
  U1 := shift1Complex (p1O_U1 k (-2))
  U01 := shift1Complex (p1O_U01 k)
  r0 := twoTermSemiMap
    ⟨fun x => ⟨x.1, fun _ h => Bool.noConfusion h⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
    (fun _ => rfl)
  r1 := twoTermSemiMap
    ⟨fun x => ⟨x.1, fun _ h => Bool.noConfusion h⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩
    (fun _ => rfl)

private lemma p1Euler_isBLF (k : Type) [Field k] : (p1Euler k).IsBoundedLocallyFree :=
  ⟨twoTermComplex_isBoundedFree _ (p1O_U0_free k) (prodMod_isFree (p1O_U0_free k) (p1O_U0_free k)),
   twoTermComplex_isBoundedFree _ (p1O_U1_free k (-2)) (prodMod_isFree (p1O_U1_free k (-1)) (p1O_U1_free k (-1))),
   twoTermComplex_isBoundedFree _ (p1O_U01_free k) (prodMod_isFree (p1O_U01_free k) (p1O_U01_free k))⟩

private lemma p1F_isBLF (k : Type) [Field k] : (p1F k).IsBoundedLocallyFree :=
  ⟨twoTermComplex_isBoundedFree _ (p1O_U0_free k) (zeroMod_isFree _),
   twoTermComplex_isBoundedFree _ (p1O_U1_free k (-2)) (zeroMod_isFree _),
   twoTermComplex_isBoundedFree _ (p1O_U01_free k) (zeroMod_isFree _)⟩

/-- The projection morphism `φ : p1Euler → p1F` (identity in degree `-1`, zero elsewhere). -/
private def p1Phi (k : Type) [Field k] : Cover2Mor (p1Euler k) (p1F k) where
  m0 := twoTermChainMap (RLin.id (p1O_U0 k)) ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)
  m1 := twoTermChainMap (RLin.id (p1O_U1 k (-2))) ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)
  m01 := twoTermChainMap (RLin.id (p1O_U01 k)) ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)
  comm0 := fun n x => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact shift1Complex_subsingleton h1 _ _
  comm1 := fun n x => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact shift1Complex_subsingleton h1 _ _

/-- The zero morphism `ψ = 0 : p1Euler → p1F`. -/
private def p1Psi (k : Type) [Field k] : Cover2Mor (p1Euler k) (p1F k) where
  m0 := twoTermChainMap
    ⟨fun _ => (p1O_U0 k).zero, fun _ _ => ((p1O_U0 k).zero_add _).symm, fun r _ => (rm_smul_zero _ r).symm⟩
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)
  m1 := twoTermChainMap
    ⟨fun _ => (p1O_U1 k (-2)).zero, fun _ _ => ((p1O_U1 k (-2)).zero_add _).symm, fun r _ => (rm_smul_zero _ r).symm⟩
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)
  m01 := twoTermChainMap
    ⟨fun _ => (p1O_U01 k).zero, fun _ _ => ((p1O_U01 k).zero_add _).symm, fun r _ => (rm_smul_zero _ r).symm⟩
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)
  comm0 := fun n x => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact shift1Complex_subsingleton h1 _ _
  comm1 := fun n x => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact shift1Complex_subsingleton h1 _ _

/-- Local homotopy `h0` on `U0`: `h0(a, b) = b` in degree `0 → -1`. -/
private def p1Hom0 (k : Type) [Field k] : ChainHomotopy (p1Phi k).m0 (p1Psi k).m0 where
  h := fun n =>
    if h1 : n = -1 then by
      subst h1
      exact ⟨fun x => x.2, fun _ _ => rfl, fun _ _ => rfl⟩
    else
      { toFun := fun _ => ((p1F k).U0.obj n).zero
        map_add := fun _ _ => (((p1F k).U0.obj n).zero_add _).symm
        map_smul := fun r _ => (rm_smul_zero _ r).symm }
  homotopy := fun n x => by
    by_cases h1 : n = -2
    · subst h1
      change (p1O_U0 k).sub x (p1O_U0 k).zero = (p1O_U0 k).add (p1O_U0 k).zero x
      exact (rm_sub_zero (p1O_U0 k) x).trans ((p1O_U0 k).zero_add x).symm
    · have hne1 : n + 1 ≠ -1 := by omega
      exact shift1Complex_subsingleton hne1 _ _

/-- Local homotopy `h1` on `U1`: `h1(a, b) = -t⁻¹·a` in degree `0 → -1`. -/
private def p1Hom1 (k : Type) [Field k] : ChainHomotopy (p1Phi k).m1 (p1Psi k).m1 :=
  let sInv : RLin (p1O_U1 k (-1)) (p1O_U1 k (-2)) :=
    subMonoidShift expInt p1P1_zero p1P1_add (p1O1_mul (-1)) (p1O1_mul (-2)) (-1 : Int) (-1 : k)
      (fun e he => by
        change decide (e + -(-1) ≤ -1) = false
        simp only [p1O1Pred, decide_eq_false_iff_not] at he ⊢; omega)
  { h := fun n =>
      if h1 : n = -1 then by
        subst h1
        exact ⟨fun x => sInv.toFun x.1, fun x y => sInv.map_add x.1 y.1, fun r x => sInv.map_smul r x.1⟩
      else
        { toFun := fun _ => ((p1F k).U1.obj n).zero
          map_add := fun _ _ => (((p1F k).U1.obj n).zero_add _).symm
          map_smul := fun r _ => (rm_smul_zero _ r).symm }
    homotopy := fun n x => by
      by_cases h1 : n = -2
      · subst h1
        change (p1O_U1 k (-2)).sub x (p1O_U1 k (-2)).zero =
          (p1O_U1 k (-2)).add (p1O_U1 k (-2)).zero (sInv.toFun ((eulerDiff1 k).toFun x).1)
        refine (rm_sub_zero (p1O_U1 k (-2)) x).trans (Eq.trans ?_ ((p1O_U1 k (-2)).zero_add _).symm)
        apply Subtype.ext
        apply maExt; intro e
        change maCoeff x.1 e = maCoeff (maMul (maMonomial expInt (-1) (-1)) (maMul (maMonomial expInt 1 (-1)) x.1)) e
        rw [maCoeff_mul_monomial, maCoeff_mul_monomial, ← mul_assoc]
        have h11 : (-1 : k) * (-1 : k) = 1 := by rw [neg_mul_neg, one_mul]
        have heq : expInt.esub (expInt.esub e (-1)) 1 = e := by
          change (e + -(-1)) + -1 = e; omega
        rw [h11, one_mul, heq]
      · have hne1 : n + 1 ≠ -1 := by omega
        exact shift1Complex_subsingleton hne1 _ _ }

/-- The 0-cocycle `z = ((1, 0), (0, t⁻¹), t⁻¹)` in `cech2 (p1Euler k)` in degree `-1 + 1 = 0`. -/
private def p1Z (k : Type) [Field k] : ((cech2 (p1Euler k)).obj (-1 + 1)).Carrier :=
  let a0 : (prodMod (p1O_U0 k) (p1O_U0 k)).Carrier :=
    (⟨maMonomial expInt 0 1, fun e he => by
      rw [maCoeff_monomial]
      cases expInt.dec 0 e with
      | isTrue h => subst h; exact Bool.noConfusion he
      | isFalse _ => rfl⟩,
     (p1O_U0 k).zero)
  let a1 : (prodMod (p1O_U1 k (-1)) (p1O_U1 k (-1))).Carrier :=
    ((p1O_U1 k (-1)).zero,
     ⟨maMonomial expInt (-1) 1, fun e he => by
      rw [maCoeff_monomial]
      cases expInt.dec (-1) e with
      | isTrue h => subst h; exact Bool.noConfusion he
      | isFalse _ => rfl⟩)
  let b : (p1O_U01 k).Carrier := ⟨maMonomial expInt (-1) 1, fun _ h => Bool.noConfusion h⟩
  (a0, a1, b)

private lemma p1Z_isCocycle (k : Type) [Field k] : IsCocycle (cech2 (p1Euler k)) (-1 + 1) (p1Z k) := by
  refine Prod.ext (twoTermComplex_subsingleton (by omega) (by omega) _ _) (Prod.ext (twoTermComplex_subsingleton (by omega) (by omega) _ _) ?_)
  apply Prod.ext
  · apply Subtype.ext; apply maExt; intro e
    change maCoeff (maAdd (maAdd (maZero expInt) (maNeg (maMonomial expInt 0 1)))
      (maNeg (maMul (maMonomial expInt 1 (-1)) (maMonomial expInt (-1) 1)))) e = 0
    rw [maCoeff_add, maCoeff_add, maCoeff_zero, zero_add, maCoeff_neg, maCoeff_neg,
      maCoeff_mul_monomial, maCoeff_monomial, maCoeff_monomial]
    have hiff : (-1 : Int) = expInt.esub e 1 ↔ (0 : Int) = e := by
      change (-1 : Int) = e + -1 ↔ 0 = e; omega
    cases expInt.dec 0 e with
    | isTrue ht =>
      cases expInt.dec (-1) (expInt.esub e 1) with
      | isTrue _ => rw [mul_one, neg_neg, neg_add_cancel]
      | isFalse hf => exact absurd (hiff.mpr ht) hf
    | isFalse hf =>
      cases expInt.dec (-1) (expInt.esub e 1) with
      | isTrue ht => exact absurd (hiff.mp ht) hf
      | isFalse _ => rw [mul_zero, neg_zero, add_zero]
  · apply Subtype.ext; apply maExt; intro e
    change maCoeff (maAdd (maAdd (maMonomial expInt (-1) 1) (maNeg (maZero expInt)))
      (maNeg (maMonomial expInt (-1) 1))) e = 0
    rw [maCoeff_add, maCoeff_add, maCoeff_neg, maCoeff_neg, maCoeff_zero, neg_zero, add_zero,
      add_comm, neg_add_cancel]

private lemma p1Phi_not_coboundary (k : Type) [Field k] :
    ¬ IsCoboundary (cech2 (p1F k)) (-1)
      (((cech2 (p1F k)).obj (-1 + 1)).sub
        (((cech2Mor (p1Phi k)).f (-1 + 1)).toFun (p1Z k))
        (((cech2Mor (p1Psi k)).f (-1 + 1)).toFun (p1Z k))) := by
  rintro ⟨⟨u0, u1, _u01⟩, hu⟩
  have h2 := congrArg (fun t => t.2.2) hu
  have hcoeff := congrArg (fun x : (p1O_U01 k).Carrier => maCoeff x.1 (-1 : Int)) h2
  have hu0_zero : maCoeff u0.1 (-1 : Int) = 0 := u0.2 (-1) (by decide)
  have hu1_zero : maCoeff u1.1 (-1 : Int) = 0 := u1.2 (-1) (by decide)
  change maCoeff (maAdd (maAdd u1.1 (maNeg u0.1)) (maNeg (maZero expInt))) (-1 : Int) =
    maCoeff (maAdd (maMonomial expInt (-1) 1) (maNeg (maZero expInt))) (-1 : Int) at hcoeff
  rw [maCoeff_add, maCoeff_add, maCoeff_neg, maCoeff_neg, maCoeff_zero,
    hu1_zero, hu0_zero, maCoeff_add, maCoeff_neg, maCoeff_zero, maCoeff_monomial] at hcoeff
  change 0 + -0 + -0 = 1 + -0 at hcoeff
  rw [neg_zero, add_zero, add_zero, add_zero] at hcoeff
  exact k_zero_ne_one hcoeff

/-- Proof of (1a): `p1Phi` and `p1Psi` are locally homotopic on `U0, U1` yet distinct in `D(ℙ¹_k)`. -/
private theorem proof_1a (k : Type) [Field k] :
    ∃ (X : RingedCover2 k) (E F : Cover2Complex X) (φ ψ : Cover2Mor E F),
      E.IsBoundedLocallyFree ∧ F.IsBoundedLocallyFree ∧
      Nonempty (ChainHomotopy φ.m0 ψ.m0) ∧
      Nonempty (ChainHomotopy φ.m1 ψ.m1) ∧
      ¬ DerivedEq2 φ ψ := by
  refine ⟨P1Cover k, p1Euler k, p1F k, p1Phi k, p1Psi k,
    p1Euler_isBLF k, p1F_isBLF k, ⟨p1Hom0 k⟩, ⟨p1Hom1 k⟩, ?_⟩
  intro hEq
  have hcob := derivedEq2_cohom hEq (-1) (p1Z k) (p1Z_isCocycle k)
  exact p1Phi_not_coboundary k hcob

/-- Direct sum of two `Cover2Complex`es (for Part 2b). -/
private def prodComplex {R : Type} [CommRing R] (E F : Complex R) : Complex R where
  obj := fun n => prodMod (E.obj n) (F.obj n)
  d := fun n =>
    { toFun := fun x => ((E.d n).toFun x.1, (F.d n).toFun x.2)
      map_add := fun _ _ => Prod.ext ((E.d n).map_add _ _) ((F.d n).map_add _ _)
      map_smul := fun _ _ => Prod.ext ((E.d n).map_smul _ _) ((F.d n).map_smul _ _) }
  d_sq := fun n x => Prod.ext (E.d_sq n x.1) (F.d_sq n x.2)

private lemma prodComplex_isBoundedFree {R : Type} [CommRing R] {E F : Complex R}
    (hE : E.IsBoundedFree) (hF : F.IsBoundedFree) : (prodComplex E F).IsBoundedFree := by
  rcases hE with ⟨⟨a1, b1, hbE⟩, hfE⟩
  rcases hF with ⟨⟨a2, b2, hbF⟩, hfF⟩
  refine ⟨⟨min a1 a2, max b1 b2, fun n hn ⟨x, y⟩ => ?_⟩, fun n => prodMod_isFree (hfE n) (hfF n)⟩
  have h1 : n < a1 ∨ b1 < n := by omega
  have h2 : n < a2 ∨ b2 < n := by omega
  exact Prod.ext (hbE n h1 x) (hbF n h2 y)

private def prodCover2 {k : Type} [Field k] {X : RingedCover2 k}
    (E F : Cover2Complex X) : Cover2Complex X where
  U0 := prodComplex E.U0 F.U0
  U1 := prodComplex E.U1 F.U1
  U01 := prodComplex E.U01 F.U01
  r0 := { f := fun n =>
            { toFun := fun x => ((E.r0.f n).toFun x.1, (F.r0.f n).toFun x.2)
              map_add := fun _ _ => Prod.ext ((E.r0.f n).map_add _ _) ((F.r0.f n).map_add _ _)
              map_smul := fun _ _ => Prod.ext ((E.r0.f n).map_smul _ _) ((F.r0.f n).map_smul _ _) }
          comm := fun n x => Prod.ext (E.r0.comm n x.1) (F.r0.comm n x.2) }
  r1 := { f := fun n =>
            { toFun := fun x => ((E.r1.f n).toFun x.1, (F.r1.f n).toFun x.2)
              map_add := fun _ _ => Prod.ext ((E.r1.f n).map_add _ _) ((F.r1.f n).map_add _ _)
              map_smul := fun _ _ => Prod.ext ((E.r1.f n).map_smul _ _) ((F.r1.f n).map_smul _ _) }
          comm := fun n x => Prod.ext (E.r1.comm n x.1) (F.r1.comm n x.2) }

private def unipotentMap {R : Type} [CommRing R] {E F : Complex R} (φ : ChainMap E F) (sign : Bool) :
    ChainMap (prodComplex E F) (prodComplex E F) where
  f := fun n =>
    { toFun := fun x => (x.1, if sign then (F.obj n).add x.2 ((φ.f n).toFun x.1)
                               else (F.obj n).sub x.2 ((φ.f n).toFun x.1))
      map_add := fun x y => Prod.ext rfl (by
        cases sign
        · simp only [Bool.false_eq_true, ↓reduceIte, prodComplex, prodMod]
          rw [(φ.f n).map_add, rm_sub_add_distrib]
        · simp only [↓reduceIte, prodComplex, prodMod]
          rw [(φ.f n).map_add, rm_add4])
      map_smul := fun r x => Prod.ext rfl (by
        cases sign
        · simp only [Bool.false_eq_true, ↓reduceIte, prodComplex, prodMod]
          rw [(φ.f n).map_smul, ← rm_smul_sub]
        · simp only [↓reduceIte, prodComplex, prodMod]
          rw [(φ.f n).map_smul, ← (F.obj n).smul_add]) }
  comm := fun n x => Prod.ext rfl (by
    cases sign
    · simp only [Bool.false_eq_true, ↓reduceIte, prodComplex]
      rw [rlin_map_sub, φ.comm]
    · simp only [↓reduceIte, prodComplex]
      rw [(F.d n).map_add, φ.comm])

private def unipotentCover2 {k : Type} [Field k] {X : RingedCover2 k}
    {E F : Cover2Complex X} (φ : Cover2Mor E F) (sign : Bool) :
    Cover2Mor (prodCover2 E F) (prodCover2 E F) where
  m0 := unipotentMap φ.m0 sign
  m1 := unipotentMap φ.m1 sign
  m01 := unipotentMap φ.m01 sign
  comm0 := fun n x => Prod.ext rfl (by
    cases sign
    · simp only [Bool.false_eq_true, ↓reduceIte, prodCover2, unipotentMap]
      rw [semilin_map_sub, φ.comm0]
    · simp only [↓reduceIte, prodCover2, unipotentMap]
      rw [(F.r0.f n).map_add, φ.comm0])
  comm1 := fun n x => Prod.ext rfl (by
    cases sign
    · simp only [Bool.false_eq_true, ↓reduceIte, prodCover2, unipotentMap]
      rw [semilin_map_sub, φ.comm1]
    · simp only [↓reduceIte, prodCover2, unipotentMap]
      rw [(F.r1.f n).map_add, φ.comm1])

/-- Proof of (2b): unipotent automorphism `[[1, 0], [φ, 1]]` on `E ⊕ F` over `ℙ¹_k`. -/
private theorem proof_2b (k : Type) [Field k] :
    ∃ (X : RingedCover2 k) (E : Cover2Complex X) (α αInv : Cover2Mor E E),
      E.IsBoundedLocallyFree ∧
      α.comp αInv = Cover2Mor.id E ∧ αInv.comp α = Cover2Mor.id E ∧
      Nonempty (ChainHomotopy α.m0 (ChainMap.id E.U0)) ∧
      Nonempty (ChainHomotopy α.m1 (ChainMap.id E.U1)) ∧
      ¬ DerivedEq2 α (Cover2Mor.id E) := by
  let G := prodCover2 (p1Euler k) (p1F k)
  let α := unipotentCover2 (p1Phi k) true
  let αInv := unipotentCover2 (p1Phi k) false
  have hBLF : G.IsBoundedLocallyFree :=
    ⟨prodComplex_isBoundedFree (p1Euler_isBLF k).1 (p1F_isBLF k).1,
     prodComplex_isBoundedFree (p1Euler_isBLF k).2.1 (p1F_isBLF k).2.1,
     prodComplex_isBoundedFree (p1Euler_isBLF k).2.2 (p1F_isBLF k).2.2⟩
  have hcm_ext : ∀ {R : Type} [CommRing R] {A B : Complex R} {f g : ChainMap A B},
      (∀ n x, (f.f n).toFun x = (g.f n).toFun x) → f = g := by
    intro R _ A B f g h
    cases f; cases g; congr; funext n
    have h1 : ∀ {M N : RingMod R} (u v : RLin M N), (∀ x, u.toFun x = v.toFun x) → u = v := by
      intro M N u v huv; cases u; cases v; congr; funext x; exact huv x
    exact h1 _ _ (h n)
  have hc2_ext : ∀ {A B : Cover2Complex (P1Cover k)} {f g : Cover2Mor A B},
      f.m0 = g.m0 → f.m1 = g.m1 → f.m01 = g.m01 → f = g := by
    intro A B f g h0 h1 h01
    cases f; cases g; simp only [Cover2Mor.mk.injEq]; exact ⟨h0, h1, h01⟩
  have hcomp1 : α.comp αInv = Cover2Mor.id G :=
    hc2_ext
      (hcm_ext fun n ⟨_, y⟩ => Prod.ext rfl (rm_add_sub_cancel ((p1F k).U0.obj n) y _))
      (hcm_ext fun n ⟨_, y⟩ => Prod.ext rfl (rm_add_sub_cancel ((p1F k).U1.obj n) y _))
      (hcm_ext fun n ⟨_, y⟩ => Prod.ext rfl (rm_add_sub_cancel ((p1F k).U01.obj n) y _))
  have hcomp2 : αInv.comp α = Cover2Mor.id G :=
    hc2_ext
      (hcm_ext fun n ⟨_, y⟩ => Prod.ext rfl (rm_sub_add_cancel ((p1F k).U0.obj n) y _))
      (hcm_ext fun n ⟨_, y⟩ => Prod.ext rfl (rm_sub_add_cancel ((p1F k).U1.obj n) y _))
      (hcm_ext fun n ⟨_, y⟩ => Prod.ext rfl (rm_sub_add_cancel ((p1F k).U01.obj n) y _))
  have hHom : ∀ {R : Type} [CommRing R] {A B : Complex R} {f z : ChainMap A B}
      (hz : ∀ n x, (z.f n).toFun x = (B.obj n).zero)
      (H : ChainHomotopy f z),
      ChainHomotopy (unipotentMap f true) (ChainMap.id (prodComplex A B)) := by
    intro R _ A B f z hz H
    exact {
      h := fun n =>
        { toFun := fun x => ((A.obj n).zero, (H.h n).toFun x.1)
          map_add := fun x y => Prod.ext ((A.obj n).zero_add _).symm ((H.h n).map_add x.1 y.1)
          map_smul := fun r x => Prod.ext (rm_smul_zero _ r).symm ((H.h n).map_smul r x.1) }
      homotopy := fun n ⟨x1, x2⟩ => Prod.ext (by
        change (A.obj (n + 1)).sub x1 x1 = (A.obj (n + 1)).add ((A.d n).toFun (A.obj n).zero) (A.obj (n + 1)).zero
        rw [rm_sub_self, rlin_map_zero, (A.obj (n + 1)).add_zero]) (by
        have h1 := H.homotopy n x1
        rw [hz (n + 1) x1, rm_sub_zero] at h1
        change (B.obj (n + 1)).sub ((B.obj (n + 1)).add x2 ((f.f (n + 1)).toFun x1)) x2 =
          (B.obj (n + 1)).add ((B.d n).toFun ((H.h n).toFun x1)) ((H.h (n + 1)).toFun ((A.d (n + 1)).toFun x1))
        rw [(B.obj (n + 1)).add_comm x2, rm_sub_add_cancel, h1])
    }
  have hz0 : ∀ n x, ((p1Psi k).m0.f n).toFun x = ((p1F k).U0.obj n).zero := fun n x => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact shift1Complex_subsingleton h1 _ _
  have hz1 : ∀ n x, ((p1Psi k).m1.f n).toFun x = ((p1F k).U1.obj n).zero := fun n x => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact shift1Complex_subsingleton h1 _ _
  refine ⟨P1Cover k, G, α, αInv, hBLF, hcomp1, hcomp2,
    ⟨hHom hz0 (p1Hom0 k)⟩, ⟨hHom hz1 (p1Hom1 k)⟩, ?_⟩
  intro hEq
  let zG : ((cech2 G).obj (-1 + 1)).Carrier :=
    (((p1Z k).1, ((p1F k).U0.obj (-1 + 1)).zero),
     ((p1Z k).2.1, ((p1F k).U1.obj (-1 + 1)).zero),
     ((p1Z k).2.2, ((p1F k).U01.obj (-1 + 1 - 1)).zero))
  have hzG_cyc : IsCocycle (cech2 G) (-1 + 1) zG := by
    have hZ : ((cech2 (p1Euler k)).d (-1 + 1)).toFun (p1Z k) =
        ((cech2 (p1Euler k)).obj (-1 + 1 + 1)).zero := p1Z_isCocycle k
    have hZ0 := congrArg Prod.fst hZ
    have hZ1 := congrArg (fun t => t.2.1) hZ
    have hZ2 := congrArg (fun t => t.2.2) hZ
    exact Prod.ext (Prod.ext hZ0 (shift1Complex_subsingleton (by omega) _ _))
      (Prod.ext (Prod.ext hZ1 (shift1Complex_subsingleton (by omega) _ _))
        (Prod.ext hZ2 (shift1Complex_subsingleton (by omega) _ _)))
  rcases derivedEq2_cohom hEq (-1) zG hzG_cyc with ⟨⟨⟨_u0, v0⟩, ⟨_u1, v1⟩, ⟨_u01, _v01⟩⟩, hv⟩
  have h2 := congrArg (fun t => t.2.2.2) hv
  have hcoeff := congrArg (fun x : (p1O_U01 k).Carrier => maCoeff x.1 (-1 : Int)) h2
  have hv0_zero : maCoeff v0.1 (-1 : Int) = 0 := v0.2 (-1) (by decide)
  have hv1_zero : maCoeff v1.1 (-1 : Int) = 0 := v1.2 (-1) (by decide)
  change maCoeff (maAdd (maAdd v1.1 (maNeg v0.1)) (maNeg (maZero expInt))) (-1 : Int) =
    maCoeff (maAdd (maAdd (maZero expInt) (maMonomial expInt (-1) 1)) (maNeg (maZero expInt))) (-1 : Int) at hcoeff
  rw [maCoeff_add, maCoeff_add, maCoeff_neg, maCoeff_neg, maCoeff_zero,
    hv1_zero, hv0_zero, maCoeff_add, maCoeff_add, maCoeff_neg, maCoeff_zero, maCoeff_monomial] at hcoeff
  change 0 + -0 + -0 = 0 + 1 + -0 at hcoeff
  rw [neg_zero, add_zero, add_zero, zero_add, add_zero] at hcoeff
  exact k_zero_ne_one hcoeff

/-! ## Section 6: Iterated Čech Complex `cech3` and 3-Open Obstruction on `ℙ²_k` (Part 3b) -/

private def cech3C01 {k : Type} [Field k] {X : RingedCover3 k} (E : Cover3Complex X) : AbComplex :=
  cone2 (forgetSemiChainMap E.r0_01) (forgetSemiChainMap E.r1_01)

private def cech3C0212 {k : Type} [Field k] {X : RingedCover3 k} (E : Cover3Complex X) : AbComplex :=
  cone2 (forgetSemiChainMap E.r02_012) (forgetSemiChainMap E.r12_012)

private def cech3Left {k : Type} [Field k] {X : RingedCover3 k} (E : Cover3Complex X) :
    AbChainMap (cech3C01 E) (cech3C0212 E) :=
  cone2Mor (forgetSemiChainMap E.r0_02) (forgetSemiChainMap E.r1_12) (forgetSemiChainMap E.r01_012)
    (fun n x => (E.comm_0 n x).symm) (fun n x => (E.comm_1 n x).symm)

private def cech3Right {k : Type} [Field k] {X : RingedCover3 k} (E : Cover3Complex X) :
    AbChainMap (forgetComplex E.U2) (cech3C0212 E) where
  f := fun n =>
    { toFun := fun a2 => ((E.r2_02.f n).toFun a2, (E.r2_12.f n).toFun a2, (E.U012.obj (n - 1)).zero)
      map_add := fun x y =>
        Prod.ext ((E.r2_02.f n).map_add x y)
          (Prod.ext ((E.r2_12.f n).map_add x y) ((E.U012.obj (n - 1)).zero_add _).symm) }
  comm := fun n a2 => by
    refine Prod.ext (E.r2_02.comm n a2) (Prod.ext (E.r2_12.comm n a2) ?_)
    have hCore : (E.U012.obj n).sub
        ((E.U012.obj n).sub ((E.r12_012.f n).toFun ((E.r2_12.f n).toFun a2))
          ((E.r02_012.f n).toFun ((E.r2_02.f n).toFun a2)))
        ((Int.sub_add_cancel n 1) ▸ (E.U012.d (n - 1)).toFun (E.U012.obj (n - 1)).zero) =
        (E.U012.obj n).zero := by
      have hZ : ∀ {m1 m2 : Int} (hm : m1 = m2),
          (hm ▸ (E.U012.obj m1).zero : (E.U012.obj m2).Carrier) = (E.U012.obj m2).zero := by
        intro m1 m2 hm; subst hm; rfl
      rw [rlin_map_zero (E.U012.d (n - 1)), hZ, rm_sub_zero, ← E.comm_2 n a2, rm_sub_self]
    have hZ : ∀ {m1 m2 : Int} (hm : m1 = m2),
        (hm ▸ (E.U012.obj m1).zero : (E.U012.obj m2).Carrier) = (E.U012.obj m2).zero := by
      intro m1 m2 hm; subst hm; rfl
    exact (congrArg (fun t => ((Int.add_sub_cancel n 1).symm ▸ t : (E.U012.obj (n + 1 - 1)).Carrier)) hCore).trans (hZ _)

/-- The 3-open Čech total complex built by iterating `cone2`. -/
private def cech3 {k : Type} [Field k] {X : RingedCover3 k} (E : Cover3Complex X) : AbComplex :=
  cone2 (cech3Left E) (cech3Right E)

private def cech3Mor01 {k : Type} [Field k] {X : RingedCover3 k}
    {E F : Cover3Complex X} (φ : Cover3Mor E F) : AbChainMap (cech3C01 E) (cech3C01 F) :=
  cone2Mor (rA := forgetSemiChainMap E.r0_01) (rB := forgetSemiChainMap E.r1_01)
    (rA' := forgetSemiChainMap F.r0_01) (rB' := forgetSemiChainMap F.r1_01)
    (forgetChainMap φ.m0) (forgetChainMap φ.m1) (forgetChainMap φ.m01)
    φ.comm0_01 φ.comm1_01

private def cech3Mor0212 {k : Type} [Field k] {X : RingedCover3 k}
    {E F : Cover3Complex X} (φ : Cover3Mor E F) : AbChainMap (cech3C0212 E) (cech3C0212 F) :=
  cone2Mor (rA := forgetSemiChainMap E.r02_012) (rB := forgetSemiChainMap E.r12_012)
    (rA' := forgetSemiChainMap F.r02_012) (rB' := forgetSemiChainMap F.r12_012)
    (forgetChainMap φ.m02) (forgetChainMap φ.m12) (forgetChainMap φ.m012)
    φ.comm02_012 φ.comm12_012

private def cech3Mor {k : Type} [Field k] {X : RingedCover3 k}
    {E F : Cover3Complex X} (φ : Cover3Mor E F) : AbChainMap (cech3 E) (cech3 F) :=
  cone2Mor (rA := cech3Left E) (rB := cech3Right E) (rA' := cech3Left F) (rB' := cech3Right F)
    (cech3Mor01 φ) (forgetChainMap φ.m2) (cech3Mor0212 φ)
    (fun n ⟨a0, a1, b01⟩ => Prod.ext (φ.comm0_02 n a0) (Prod.ext (φ.comm1_12 n a1) (φ.comm01_012 (n - 1) b01)))
    (fun n a2 => Prod.ext (φ.comm2_02 n a2) (Prod.ext (φ.comm2_12 n a2) (rlin_map_zero (φ.m012.f (n - 1))).symm))

private lemma cech3Mor_isQuasiIso {k : Type} [Field k] {X : RingedCover3 k}
    {E F : Cover3Complex X} {φ : Cover3Mor E F} (hφ : φ.IsQuasiIso) :
    (cech3Mor φ).IsQuasiIso := by
  rcases hφ with ⟨h0, h1, h2, h01, h02, h12, h012⟩
  have hm01 : (cech3Mor01 φ).IsQuasiIso :=
    cone2Mor_isQuasiIso (rA := forgetSemiChainMap E.r0_01) (rB := forgetSemiChainMap E.r1_01)
      (rA' := forgetSemiChainMap F.r0_01) (rB' := forgetSemiChainMap F.r1_01)
      (forgetChainMap φ.m0) (forgetChainMap φ.m1) (forgetChainMap φ.m01)
      φ.comm0_01 φ.comm1_01
      (forgetChainMap_isQuasiIso h0) (forgetChainMap_isQuasiIso h1) (forgetChainMap_isQuasiIso h01)
  have hm0212 : (cech3Mor0212 φ).IsQuasiIso :=
    cone2Mor_isQuasiIso (rA := forgetSemiChainMap E.r02_012) (rB := forgetSemiChainMap E.r12_012)
      (rA' := forgetSemiChainMap F.r02_012) (rB' := forgetSemiChainMap F.r12_012)
      (forgetChainMap φ.m02) (forgetChainMap φ.m12) (forgetChainMap φ.m012)
      φ.comm02_012 φ.comm12_012
      (forgetChainMap_isQuasiIso h02) (forgetChainMap_isQuasiIso h12) (forgetChainMap_isQuasiIso h012)
  exact cone2Mor_isQuasiIso (rA := cech3Left E) (rB := cech3Right E)
    (rA' := cech3Left F) (rB' := cech3Right F)
    (cech3Mor01 φ) (forgetChainMap φ.m2) (cech3Mor0212 φ) _ _
    hm01 (forgetChainMap_isQuasiIso h2) hm0212

/-- Canonical inclusion `E.U012.obj m → (cech3 E).obj (m + 2)` into the triple-overlap slot. -/
private def cech3Incl {k : Type} [Field k] {X : RingedCover3 k} (E : Cover3Complex X)
    (m : Int) (c : (E.U012.obj m).Carrier) : ((cech3 E).obj (m + 2)).Carrier :=
  have hm : m = m + 2 - 1 - 1 := by omega
  (((E.U0.obj (m + 2)).zero, (E.U1.obj (m + 2)).zero, (E.U01.obj (m + 2 - 1)).zero),
   (E.U2.obj (m + 2)).zero,
   ((E.U02.obj (m + 2 - 1)).zero, (E.U12.obj (m + 2 - 1)).zero, hm ▸ c))

private lemma cech3Incl_zero {k : Type} [Field k] {X : RingedCover3 k} (E : Cover3Complex X) (m : Int) :
    cech3Incl E m (E.U012.obj m).zero = ((cech3 E).obj (m + 2)).zero := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
  exact ab_cast_zero (forgetComplex E.U012) (by omega : m = m + 2 - 1 - 1)

private lemma cech3Incl_sub {k : Type} [Field k] {X : RingedCover3 k} (E : Cover3Complex X)
    (m : Int) (x y : (E.U012.obj m).Carrier) :
    ((cech3 E).obj (m + 2)).sub (cech3Incl E m x) (cech3Incl E m y) =
      cech3Incl E m ((E.U012.obj m).sub x y) := by
  refine Prod.ext (Prod.ext (rm_sub_self _ _) (Prod.ext (rm_sub_self _ _) (rm_sub_self _ _)))
    (Prod.ext (rm_sub_self _ _) (Prod.ext (rm_sub_self _ _) (Prod.ext (rm_sub_self _ _) ?_)))
  exact (ab_cast_sub (forgetComplex E.U012) (by omega : m = m + 2 - 1 - 1) x y).symm

private lemma cech3Mor_incl {k : Type} [Field k] {X : RingedCover3 k}
    {E F : Cover3Complex X} (φ : Cover3Mor E F) (m : Int) (c : (E.U012.obj m).Carrier) :
    ((cech3Mor φ).f (m + 2)).toFun (cech3Incl E m c) = cech3Incl F m ((φ.m012.f m).toFun c) := by
  refine Prod.ext
    (Prod.ext (rlin_map_zero (φ.m0.f (m + 2)))
      (Prod.ext (rlin_map_zero (φ.m1.f (m + 2))) (rlin_map_zero (φ.m01.f (m + 2 - 1)))))
    (Prod.ext (rlin_map_zero (φ.m2.f (m + 2)))
      (Prod.ext (rlin_map_zero (φ.m02.f (m + 2 - 1)))
        (Prod.ext (rlin_map_zero (φ.m12.f (m + 2 - 1))) ?_)))
  exact (ab_cast_map (forgetChainMap φ.m012) (by omega : m = m + 2 - 1 - 1) c).symm

private lemma cone2Diff_zero_third {A B C : AbComplex} (rA : AbChainMap A C) (rB : AbChainMap B C)
    (n : Int) (c : (C.obj (n - 1)).Carrier) :
    ((cone2 rA rB).d n).toFun ((A.obj n).zero, (B.obj n).zero, c) =
      ((A.obj (n + 1)).zero, (B.obj (n + 1)).zero,
       (Int.add_sub_cancel n 1).symm ▸
         ((C.obj n).neg ((Int.sub_add_cancel n 1) ▸ (C.d (n - 1)).toFun c))) := by
  refine Prod.ext (abhom_map_zero (A.d n)) (Prod.ext (abhom_map_zero (B.d n)) ?_)
  dsimp only [cone2, cone2Diff]
  rw [abhom_map_zero (rB.f n), abhom_map_zero (rA.f n), ab_sub_self]
  congr 1
  change (C.obj n).add (C.obj n).zero _ = _
  exact (C.obj n).zero_add _

private lemma cech3Diff_incl {k : Type} [Field k] {X : RingedCover3 k} (E : Cover3Complex X)
    (m : Int) (c : (E.U012.obj m).Carrier) :
    ((cech3 E).d (m + 2)).toFun (cech3Incl E m c) =
      (by omega : m + 1 + 2 = m + 2 + 1) ▸ cech3Incl E (m + 1) ((E.U012.d m).toFun c) := by
  have heq : m + 1 + 2 = m + 2 + 1 := by omega
  have h1 : ∀ (c' : ((forgetComplex E.U012).obj m).Carrier)
      (n : Int) (h1 : m = n - 1 - 1) (h2 : m + 1 = n + 1 - 1 - 1),
      let z3 : ((cech3C0212 E).obj (n - 1)).Carrier :=
        (((forgetComplex E.U02).obj (n - 1)).zero, ((forgetComplex E.U12).obj (n - 1)).zero, h1 ▸ c')
      ((cech3 E).d n).toFun
        (((cech3C01 E).obj n).zero, ((forgetComplex E.U2).obj n).zero, z3) =
        (((cech3C01 E).obj (n + 1)).zero, ((forgetComplex E.U2).obj (n + 1)).zero,
          (((forgetComplex E.U02).obj (n + 1 - 1)).zero, ((forgetComplex E.U12).obj (n + 1 - 1)).zero,
            h2 ▸ ((forgetComplex E.U012).d m).toFun c')) := by
    intro c' n h1 h2 z3
    dsimp only [cech3]
    rw [cone2Diff_zero_third (cech3Left E) (cech3Right E) n z3]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have hinner := cone2Diff_zero_third (forgetSemiChainMap E.r02_012) (forgetSemiChainMap E.r12_012) (n - 1) (h1 ▸ c')
    change (Int.add_sub_cancel n 1).symm ▸
      ((cech3C0212 E).obj n).neg
        ((Int.sub_add_cancel n 1) ▸
          ((cone2 (forgetSemiChainMap E.r02_012) (forgetSemiChainMap E.r12_012)).d (n - 1)).toFun
            (((forgetComplex E.U02).obj (n - 1)).zero, ((forgetComplex E.U12).obj (n - 1)).zero, h1 ▸ c')) = _
    rw [hinner]
    have hstep2 : ∀ (p q r s : Int) (hp : m = p) (hpq : p + 1 = q) (hqr : q + 1 = r) (hrs : r = s)
        (h_q : q = q + 1 - 1) (h_fin : m + 1 = s - 1),
        let C := cech3C0212 E
        (hrs ▸ (C.obj r).neg
          (hqr ▸ (((forgetComplex E.U02).obj (q + 1)).zero, ((forgetComplex E.U12).obj (q + 1)).zero,
            (h_q ▸ ((forgetComplex E.U012).obj q).neg
              (hpq ▸ ((forgetComplex E.U012).d p).toFun (hp ▸ c'))))) : (C.obj s).Carrier) =
          (((forgetComplex E.U02).obj s).zero, ((forgetComplex E.U12).obj s).zero,
            h_fin ▸ ((forgetComplex E.U012).d m).toFun c') := by
      intro p q r s hp hpq hqr hrs h_q h_fin
      subst hp; subst hpq; subst hqr; subst hrs
      dsimp only [cech3C0212, cone2, cone2Obj]
      refine Prod.ext (ab_neg_zero ((forgetComplex E.U02).obj (m + 1 + 1))) (Prod.ext (ab_neg_zero ((forgetComplex E.U12).obj (m + 1 + 1))) ?_)
      have hcast_neg : ∀ {u v : Int} (huv : u = v) (x : ((forgetComplex E.U012).obj u).Carrier),
          ((forgetComplex E.U012).obj v).neg (huv ▸ x) = huv ▸ ((forgetComplex E.U012).obj u).neg x := by
        intro u v huv x; subst huv; rfl
      rw [hcast_neg h_q, ab_neg_neg]
    exact hstep2 (n - 1 - 1) (n - 1) n (n + 1 - 1) h1 (Int.sub_add_cancel (n - 1) 1)
      (Int.sub_add_cancel n 1) (Int.add_sub_cancel n 1).symm (Int.add_sub_cancel (n - 1) 1).symm h2
  have hres := h1 c (m + 2) (by omega) (by omega)
  dsimp only [cech3Incl]
  refine hres.trans ?_
  have htr : ∀ (p q : Int) (hpq : p = q) (hp : m + 1 = p - 1 - 1) (hq : m + 1 = q - 1 - 1),
      ((((E.U0.obj q).zero, (E.U1.obj q).zero, (E.U01.obj (q - 1)).zero),
        (E.U2.obj q).zero,
        ((E.U02.obj (q - 1)).zero, (E.U12.obj (q - 1)).zero, hq ▸ (E.U012.d m).toFun c)) :
        ((cech3 E).obj q).Carrier) =
      hpq ▸ ((((E.U0.obj p).zero, (E.U1.obj p).zero, (E.U01.obj (p - 1)).zero),
        (E.U2.obj p).zero,
        ((E.U02.obj (p - 1)).zero, (E.U12.obj (p - 1)).zero, hp ▸ (E.U012.d m).toFun c)) :
        ((cech3 E).obj p).Carrier) := by
    intro p q hpq hp hq; subst hpq; rfl
  exact htr (m + 1 + 2) (m + 2 + 1) heq (by omega) (by omega)

/-- Cohomology relation induced by `DerivedMor3` on `U₀₁₂`. -/
private def mapsCohom012 {k : Type} [Field k] {X : RingedCover3 k} :
    {E F : Cover3Complex X} → DerivedMor3 E F →
    (n : Int) → (E.U012.obj (n + 1)).Carrier → (F.U012.obj (n + 1)).Carrier → Prop
  | _, F, .ofMor φ, n, x, y =>
      IsCoboundary F.U012 n ((F.U012.obj (n + 1)).sub ((φ.m012.f (n + 1)).toFun x) y)
  | E, _, .invQuasiIso s _, n, x, y =>
      IsCoboundary E.U012 n ((E.U012.obj (n + 1)).sub ((s.m012.f (n + 1)).toFun y) x)
  | _, _, .comp g f, n, x, z =>
      ∃ y, IsCocycle _ (n + 1) y ∧ mapsCohom012 f n x y ∧ mapsCohom012 g n y z

/-- Cohomology relation induced by `DerivedMor3` on `cech3`. -/
private def mapsCech3 {k : Type} [Field k] {X : RingedCover3 k} :
    {E F : Cover3Complex X} → DerivedMor3 E F →
    (n : Int) → ((cech3 E).obj (n + 1)).Carrier → ((cech3 F).obj (n + 1)).Carrier → Prop
  | _, F, .ofMor φ, n, x, y =>
      AbCoboundary (cech3 F) n (((cech3 F).obj (n + 1)).sub (((cech3Mor φ).f (n + 1)).toFun x) y)
  | E, _, .invQuasiIso s _, n, x, y =>
      AbCoboundary (cech3 E) n (((cech3 E).obj (n + 1)).sub (((cech3Mor s).f (n + 1)).toFun y) x)
  | _, _, .comp g f, n, x, z =>
      ∃ y, AbCocycle (cech3 _) (n + 1) y ∧ mapsCech3 f n x y ∧ mapsCech3 g n y z

private lemma derivedMor3_mapsCohom0_to_012 {k : Type} [Field k] {X : RingedCover3 k}
    {E F : Cover3Complex X} (Φ : DerivedMor3 E F) (n : Int)
    (x : (E.U0.obj (n + 1)).Carrier) (y : (F.U0.obj (n + 1)).Carrier)
    (h : Φ.MapsCohom0 n x y) :
    mapsCohom012 Φ n
      ((E.r01_012.f (n + 1)).toFun ((E.r0_01.f (n + 1)).toFun x))
      ((F.r01_012.f (n + 1)).toFun ((F.r0_01.f (n + 1)).toFun y)) := by
  induction Φ with
  | @ofMor A B φ =>
    rcases h with ⟨u, hu⟩
    refine ⟨(B.r01_012.f n).toFun ((B.r0_01.f n).toFun u), ?_⟩
    rw [B.r01_012.comm, B.r0_01.comm, hu, semilin_map_sub, semilin_map_sub,
      φ.comm0_01, φ.comm01_012]
  | @invQuasiIso A B s _ =>
    rcases h with ⟨u, hu⟩
    refine ⟨(A.r01_012.f n).toFun ((A.r0_01.f n).toFun u), ?_⟩
    rw [A.r01_012.comm, A.r0_01.comm, hu, semilin_map_sub, semilin_map_sub,
      s.comm0_01, s.comm01_012]
  | @comp A B C g f ihg ihf =>
    rcases h with ⟨z, hz, hf, hg⟩
    refine ⟨(B.r01_012.f (n + 1)).toFun ((B.r0_01.f (n + 1)).toFun z), ?_, ihf x z hf, ihg z y hg⟩
    change ((B.U012.d (n + 1)).toFun _) = _
    rw [B.r01_012.comm, B.r0_01.comm, hz, semilin_map_zero, semilin_map_zero]

private lemma derivedMor3_mapsCohom012_smul {k : Type} [Field k] {X : RingedCover3 k}
    {E F : Cover3Complex X} (Φ : DerivedMor3 E F) (n : Int) (r : X.R012)
    (x : (E.U012.obj (n + 1)).Carrier) (y : (F.U012.obj (n + 1)).Carrier)
    (h : mapsCohom012 Φ n x y) :
    mapsCohom012 Φ n ((E.U012.obj (n + 1)).smul r x) ((F.U012.obj (n + 1)).smul r y) := by
  induction Φ with
  | @ofMor A B φ =>
    rcases h with ⟨u, hu⟩
    refine ⟨(B.U012.obj n).smul r u, ?_⟩
    rw [(B.U012.d n).map_smul, hu, (φ.m012.f (n + 1)).map_smul, rm_smul_sub]
  | @invQuasiIso A B s _ =>
    rcases h with ⟨u, hu⟩
    refine ⟨(A.U012.obj n).smul r u, ?_⟩
    rw [(A.U012.d n).map_smul, hu, (s.m012.f (n + 1)).map_smul, rm_smul_sub]
  | @comp A B C g f ihg ihf =>
    rcases h with ⟨z, hz, hf, hg⟩
    refine ⟨(B.U012.obj (n + 1)).smul r z, ?_, ihf x z hf, ihg z y hg⟩
    change (B.U012.d (n + 1)).toFun ((B.U012.obj (n + 1)).smul r z) = _
    rw [(B.U012.d (n + 1)).map_smul, hz, rm_smul_zero]

private lemma derivedMor3_mapsCohom012_to_cech3 {k : Type} [Field k] {X : RingedCover3 k}
    {E F : Cover3Complex X} (Φ : DerivedMor3 E F) (n : Int)
    (x : (E.U012.obj (n + 1)).Carrier) (y : (F.U012.obj (n + 1)).Carrier)
    (h : mapsCohom012 Φ n x y) :
    mapsCech3 Φ (n + 2)
      ((by omega : n + 1 + 2 = n + 2 + 1) ▸ cech3Incl E (n + 1) x)
      ((by omega : n + 1 + 2 = n + 2 + 1) ▸ cech3Incl F (n + 1) y) := by
  have heq : n + 1 + 2 = n + 2 + 1 := by omega
  induction Φ with
  | @ofMor A B φ =>
    rcases h with ⟨u, hu⟩
    refine ⟨cech3Incl B n u, ?_⟩
    rw [cech3Diff_incl, hu, ← cech3Incl_sub, ← cech3Mor_incl]
    rw [ab_cast_sub (cech3 B) heq, ab_cast_map (cech3Mor φ) heq]
  | @invQuasiIso A B s _ =>
    rcases h with ⟨u, hu⟩
    refine ⟨cech3Incl A n u, ?_⟩
    rw [cech3Diff_incl, hu, ← cech3Incl_sub, ← cech3Mor_incl]
    rw [ab_cast_sub (cech3 A) heq, ab_cast_map (cech3Mor s) heq]
  | @comp A B C g f ihg ihf =>
    rcases h with ⟨z, hz, hf, hg⟩
    refine ⟨heq ▸ cech3Incl B (n + 1) z, ?_, ihf x z hf, ihg z y hg⟩
    change ((cech3 B).d (n + 2 + 1)).toFun (heq ▸ cech3Incl B (n + 1) z) = _
    rw [← ab_cast_d (cech3 B) heq (by omega : n + 1 + 2 + 1 = n + 2 + 1 + 1),
      cech3Diff_incl, hz, cech3Incl_zero]
    rw [ab_cast_zero (cech3 B), ab_cast_zero (cech3 B)]

private lemma derivedMor3_mapsCech3_coboundary {k : Type} [Field k] {X : RingedCover3 k}
    {E F : Cover3Complex X} (Φ : DerivedMor3 E F) (n : Int)
    (x : ((cech3 E).obj (n + 1)).Carrier) (y : ((cech3 F).obj (n + 1)).Carrier)
    (hy_cyc : AbCocycle (cech3 F) (n + 1) y)
    (h : mapsCech3 Φ n x y) (hx : AbCoboundary (cech3 E) n x) :
    AbCoboundary (cech3 F) n y := by
  induction Φ with
  | @ofMor A B φ =>
    rcases hx with ⟨u, hu⟩
    rcases h with ⟨v, hv⟩
    refine ⟨((cech3 B).obj n).sub (((cech3Mor φ).f n).toFun u) v, ?_⟩
    rw [abhom_map_sub, (cech3Mor φ).comm, hu, hv]
    change ((cech3 B).obj (n + 1)).add (((cech3Mor φ).f (n + 1)).toFun x)
      (((cech3 B).obj (n + 1)).neg (((cech3 B).obj (n + 1)).sub (((cech3Mor φ).f (n + 1)).toFun x) y)) = y
    rw [ab_neg_sub, ((cech3 B).obj (n + 1)).add_comm, ab_add_sub_cancel]
  | @invQuasiIso A B s hs =>
    rcases hx with ⟨u, hu⟩
    rcases h with ⟨v, hv⟩
    have hsy : AbCoboundary (cech3 A) n (((cech3Mor s).f (n + 1)).toFun y) := by
      refine ⟨((cech3 A).obj n).add v u, ?_⟩
      rw [((cech3 A).d n).map_add, hv, hu, ab_add_sub_cancel]
    exact (cech3Mor_isQuasiIso hs).1 n y hy_cyc hsy
  | @comp A B C g f ihg ihf =>
    rcases h with ⟨z, hz, hf, hg⟩
    exact ihg z y hy_cyc hg (ihf x z hz hf hx)


/-! ### Part 3b: Explicit `ℙ²_k` Koszul Obstruction -/

private abbrev prod3Mod {R : Type} [CommRing R] (M1 M2 M3 : RingMod R) : RingMod R :=
  prodMod M1 (prodMod M2 M3)

private lemma prod3Mod_isFree {R : Type} [CommRing R] {M1 M2 M3 : RingMod R}
    (h1 : M1.IsFreeFiniteRank) (h2 : M2.IsFreeFiniteRank) (h3 : M3.IsFreeFiniteRank) :
    (prod3Mod M1 M2 M3).IsFreeFiniteRank :=
  prodMod_isFree h1 (prodMod_isFree h2 h3)

private def p2P0 (e : Int × Int) : Bool := decide (0 ≤ e.1 ∧ 0 ≤ e.2)
private def p2P1 (e : Int × Int) : Bool := decide (0 ≤ e.2 ∧ e.1 + e.2 ≤ 0)
private def p2P2 (e : Int × Int) : Bool := decide (0 ≤ e.1 ∧ e.1 + e.2 ≤ 0)
private def p2P01 (e : Int × Int) : Bool := decide (0 ≤ e.2)
private def p2P02 (e : Int × Int) : Bool := decide (0 ≤ e.1)
private def p2P12 (e : Int × Int) : Bool := decide (e.1 + e.2 ≤ 0)
private def p2P012 (_ : Int × Int) : Bool := true

private lemma p2P0_zero : p2P0 expInt2.e0 = true := by decide
private lemma p2P1_zero : p2P1 expInt2.e0 = true := by decide
private lemma p2P2_zero : p2P2 expInt2.e0 = true := by decide
private lemma p2P01_zero : p2P01 expInt2.e0 = true := by decide
private lemma p2P02_zero : p2P02 expInt2.e0 = true := by decide
private lemma p2P12_zero : p2P12 expInt2.e0 = true := by decide
private lemma p2P012_zero : p2P012 expInt2.e0 = true := rfl

private lemma p2P0_add : ∀ a b, p2P0 a = true → p2P0 b = true → p2P0 (expInt2.eadd a b) = true := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ ha hb
  change decide (0 ≤ a1 + b1 ∧ 0 ≤ a2 + b2) = true
  simp only [p2P0, decide_eq_true_eq] at ha hb ⊢; omega

private lemma p2P1_add : ∀ a b, p2P1 a = true → p2P1 b = true → p2P1 (expInt2.eadd a b) = true := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ ha hb
  change decide (0 ≤ a2 + b2 ∧ (a1 + b1) + (a2 + b2) ≤ 0) = true
  simp only [p2P1, decide_eq_true_eq] at ha hb ⊢; omega

private lemma p2P2_add : ∀ a b, p2P2 a = true → p2P2 b = true → p2P2 (expInt2.eadd a b) = true := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ ha hb
  change decide (0 ≤ a1 + b1 ∧ (a1 + b1) + (a2 + b2) ≤ 0) = true
  simp only [p2P2, decide_eq_true_eq] at ha hb ⊢; omega

private lemma p2P01_add : ∀ a b, p2P01 a = true → p2P01 b = true → p2P01 (expInt2.eadd a b) = true := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ ha hb
  change decide (0 ≤ a2 + b2) = true
  simp only [p2P01, decide_eq_true_eq] at ha hb ⊢; omega

private lemma p2P02_add : ∀ a b, p2P02 a = true → p2P02 b = true → p2P02 (expInt2.eadd a b) = true := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ ha hb
  change decide (0 ≤ a1 + b1) = true
  simp only [p2P02, decide_eq_true_eq] at ha hb ⊢; omega

private lemma p2P12_add : ∀ a b, p2P12 a = true → p2P12 b = true → p2P12 (expInt2.eadd a b) = true := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ ha hb
  change decide ((a1 + b1) + (a2 + b2) ≤ 0) = true
  simp only [p2P12, decide_eq_true_eq] at ha hb ⊢; omega

private lemma p2P012_add : ∀ a b, p2P012 a = true → p2P012 b = true → p2P012 (expInt2.eadd a b) = true :=
  fun _ _ _ _ => rfl

/-- The standard 3-open affine cover `ℙ²_k = U₀ ∪ U₁ ∪ U₂`. -/
private def P2Cover (k : Type) [Field k] : RingedCover3 k where
  R0 := SubMonoidRing k expInt2 p2P0
  R1 := SubMonoidRing k expInt2 p2P1
  R2 := SubMonoidRing k expInt2 p2P2
  R01 := SubMonoidRing k expInt2 p2P01
  R02 := SubMonoidRing k expInt2 p2P02
  R12 := SubMonoidRing k expInt2 p2P12
  R012 := SubMonoidRing k expInt2 p2P012
  inst0 := subMonoidCommRing k expInt2 p2P0 p2P0_zero p2P0_add
  inst1 := subMonoidCommRing k expInt2 p2P1 p2P1_zero p2P1_add
  inst2 := subMonoidCommRing k expInt2 p2P2 p2P2_zero p2P2_add
  inst01 := subMonoidCommRing k expInt2 p2P01 p2P01_zero p2P01_add
  inst02 := subMonoidCommRing k expInt2 p2P02 p2P02_zero p2P02_add
  inst12 := subMonoidCommRing k expInt2 p2P12 p2P12_zero p2P12_add
  inst012 := subMonoidCommRing k expInt2 p2P012 p2P012_zero p2P012_add
  res0_01 := subMonoidRingIncl expInt2 p2P0_zero p2P0_add p2P01_zero p2P01_add (fun ⟨a, b⟩ h => by
    simp only [p2P0, p2P01, decide_eq_true_eq] at h ⊢; omega)
  res1_01 := subMonoidRingIncl expInt2 p2P1_zero p2P1_add p2P01_zero p2P01_add (fun ⟨a, b⟩ h => by
    simp only [p2P1, p2P01, decide_eq_true_eq] at h ⊢; omega)
  res0_02 := subMonoidRingIncl expInt2 p2P0_zero p2P0_add p2P02_zero p2P02_add (fun ⟨a, b⟩ h => by
    simp only [p2P0, p2P02, decide_eq_true_eq] at h ⊢; omega)
  res2_02 := subMonoidRingIncl expInt2 p2P2_zero p2P2_add p2P02_zero p2P02_add (fun ⟨a, b⟩ h => by
    simp only [p2P2, p2P02, decide_eq_true_eq] at h ⊢; omega)
  res1_12 := subMonoidRingIncl expInt2 p2P1_zero p2P1_add p2P12_zero p2P12_add (fun ⟨a, b⟩ h => by
    simp only [p2P1, p2P12, decide_eq_true_eq] at h ⊢; omega)
  res2_12 := subMonoidRingIncl expInt2 p2P2_zero p2P2_add p2P12_zero p2P12_add (fun ⟨a, b⟩ h => by
    simp only [p2P2, p2P12, decide_eq_true_eq] at h ⊢; omega)
  res01_012 := subMonoidRingIncl expInt2 p2P01_zero p2P01_add p2P012_zero p2P012_add (fun _ _ => rfl)
  res02_012 := subMonoidRingIncl expInt2 p2P02_zero p2P02_add p2P012_zero p2P012_add (fun _ _ => rfl)
  res12_012 := subMonoidRingIncl expInt2 p2P12_zero p2P12_add p2P012_zero p2P012_add (fun _ _ => rfl)
  comm_0 := rfl
  comm_1 := rfl
  comm_2 := rfl

private def p2O1Pred (m : Int) (e : Int × Int) : Bool := decide (0 ≤ e.2 ∧ e.1 + e.2 ≤ m)
private def p2O2Pred (m : Int) (e : Int × Int) : Bool := decide (0 ≤ e.1 ∧ e.1 + e.2 ≤ m)
private def p2O12Pred (m : Int) (e : Int × Int) : Bool := decide (e.1 + e.2 ≤ m)

private lemma p2O1_mul (m : Int) :
    ∀ a b, p2P1 a = true → p2O1Pred m b = true → p2O1Pred m (expInt2.eadd a b) = true := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ ha hb
  change decide (0 ≤ a2 + b2 ∧ (a1 + b1) + (a2 + b2) ≤ m) = true
  simp only [p2P1, p2O1Pred, decide_eq_true_eq] at ha hb ⊢; omega

private lemma p2O2_mul (m : Int) :
    ∀ a b, p2P2 a = true → p2O2Pred m b = true → p2O2Pred m (expInt2.eadd a b) = true := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ ha hb
  change decide (0 ≤ a1 + b1 ∧ (a1 + b1) + (a2 + b2) ≤ m) = true
  simp only [p2P2, p2O2Pred, decide_eq_true_eq] at ha hb ⊢; omega

private lemma p2O12_mul (m : Int) :
    ∀ a b, p2P12 a = true → p2O12Pred m b = true → p2O12Pred m (expInt2.eadd a b) = true := by
  intro ⟨a1, a2⟩ ⟨b1, b2⟩ ha hb
  change decide ((a1 + b1) + (a2 + b2) ≤ m) = true
  simp only [p2P12, p2O12Pred, decide_eq_true_eq] at ha hb ⊢; omega

private abbrev p2O_U0 (k : Type) [Field k] : RingMod (P2Cover k).R0 :=
  subMonoidMod k expInt2 p2P0 p2P0 p2P0_zero p2P0_add p2P0_add
private abbrev p2O_U1 (k : Type) [Field k] (m : Int) : RingMod (P2Cover k).R1 :=
  subMonoidMod k expInt2 p2P1 (p2O1Pred m) p2P1_zero p2P1_add (p2O1_mul m)
private abbrev p2O_U2 (k : Type) [Field k] (m : Int) : RingMod (P2Cover k).R2 :=
  subMonoidMod k expInt2 p2P2 (p2O2Pred m) p2P2_zero p2P2_add (p2O2_mul m)
private abbrev p2O_U01 (k : Type) [Field k] : RingMod (P2Cover k).R01 :=
  subMonoidMod k expInt2 p2P01 p2P01 p2P01_zero p2P01_add p2P01_add
private abbrev p2O_U02 (k : Type) [Field k] : RingMod (P2Cover k).R02 :=
  subMonoidMod k expInt2 p2P02 p2P02 p2P02_zero p2P02_add p2P02_add
private abbrev p2O_U12 (k : Type) [Field k] (m : Int) : RingMod (P2Cover k).R12 :=
  subMonoidMod k expInt2 p2P12 (p2O12Pred m) p2P12_zero p2P12_add (p2O12_mul m)
private abbrev p2O_U012 (k : Type) [Field k] : RingMod (P2Cover k).R012 :=
  subMonoidMod k expInt2 p2P012 p2P012 p2P012_zero p2P012_add p2P012_add

private lemma p2O_U0_free (k : Type) [Field k] : (p2O_U0 k).IsFreeFiniteRank :=
  subMonoidMod_isFreeRank1 expInt2 p2P0 p2P0 p2P0_zero p2P0_add p2P0_add (0, 0) fun ⟨a, b⟩ => by
    change decide (0 ≤ a ∧ 0 ≤ b) = decide (0 ≤ a + -0 ∧ 0 ≤ b + -0)
    exact decide_eq_decide.mpr (by omega)

private lemma p2O_U1_free (k : Type) [Field k] (m : Int) : (p2O_U1 k m).IsFreeFiniteRank :=
  subMonoidMod_isFreeRank1 expInt2 p2P1 (p2O1Pred m) p2P1_zero p2P1_add (p2O1_mul m) (m, 0) fun ⟨a, b⟩ => by
    change decide (0 ≤ b ∧ a + b ≤ m) = decide (0 ≤ b + -0 ∧ (a + -m) + (b + -0) ≤ 0)
    exact decide_eq_decide.mpr (by omega)

private lemma p2O_U2_free (k : Type) [Field k] (m : Int) : (p2O_U2 k m).IsFreeFiniteRank :=
  subMonoidMod_isFreeRank1 expInt2 p2P2 (p2O2Pred m) p2P2_zero p2P2_add (p2O2_mul m) (0, m) fun ⟨a, b⟩ => by
    change decide (0 ≤ a ∧ a + b ≤ m) = decide (0 ≤ a + -0 ∧ (a + -0) + (b + -m) ≤ 0)
    exact decide_eq_decide.mpr (by omega)

private lemma p2O_U01_free (k : Type) [Field k] : (p2O_U01 k).IsFreeFiniteRank :=
  subMonoidMod_isFreeRank1 expInt2 p2P01 p2P01 p2P01_zero p2P01_add p2P01_add (0, 0) fun ⟨_, b⟩ => by
    change decide (0 ≤ b) = decide (0 ≤ b + -0)
    exact decide_eq_decide.mpr (by omega)

private lemma p2O_U02_free (k : Type) [Field k] : (p2O_U02 k).IsFreeFiniteRank :=
  subMonoidMod_isFreeRank1 expInt2 p2P02 p2P02 p2P02_zero p2P02_add p2P02_add (0, 0) fun ⟨a, _⟩ => by
    change decide (0 ≤ a) = decide (0 ≤ a + -0)
    exact decide_eq_decide.mpr (by omega)

private lemma p2O_U12_free (k : Type) [Field k] (m : Int) : (p2O_U12 k m).IsFreeFiniteRank :=
  subMonoidMod_isFreeRank1 expInt2 p2P12 (p2O12Pred m) p2P12_zero p2P12_add (p2O12_mul m) (m, 0) fun ⟨a, b⟩ => by
    change decide (a + b ≤ m) = decide ((a + -m) + (b + -0) ≤ 0)
    exact decide_eq_decide.mpr (by omega)

private lemma p2O_U012_free (k : Type) [Field k] : (p2O_U012 k).IsFreeFiniteRank :=
  subMonoidMod_isFreeRank1 expInt2 p2P012 p2P012 p2P012_zero p2P012_add p2P012_add (0, 0) fun _ => rfl

/-- Generic Koszul differential `d_{-1}(x, y, z) = (-u·z - v·y, z - v·x, y + u·x)`. -/
private def mkKoszulDiff {k : Type} [Field k]
    {P Q2 Q1 : Int × Int → Bool}
    (hP0 : P expInt2.e0 = true) (hPadd : ∀ a b, P a = true → P b = true → P (expInt2.eadd a b) = true)
    (hQ2 : ∀ a b, P a = true → Q2 b = true → Q2 (expInt2.eadd a b) = true)
    (hQ1 : ∀ a b, P a = true → Q1 b = true → Q1 (expInt2.eadd a b) = true)
    (hu : ∀ e, Q1 e = false → Q2 (expInt2.esub e (1, 0)) = false)
    (hv : ∀ e, Q1 e = false → Q2 (expInt2.esub e (0, 1)) = false)
    (h1 : ∀ e, Q1 e = false → Q2 e = false) :
    letI : CommRing (SubMonoidRing k expInt2 P) := subMonoidCommRing k expInt2 P hP0 hPadd
    let M2 := subMonoidMod k expInt2 P Q2 hP0 hPadd hQ2
    let M1 := subMonoidMod k expInt2 P Q1 hP0 hPadd hQ1
    RLin (prod3Mod M2 M2 M2) (prod3Mod M1 M1 M1) :=
  letI : CommRing (SubMonoidRing k expInt2 P) := subMonoidCommRing k expInt2 P hP0 hPadd
  let M2 := subMonoidMod k expInt2 P Q2 hP0 hPadd hQ2
  let M1 := subMonoidMod k expInt2 P Q1 hP0 hPadd hQ1
  let sU : RLin M2 M1 := subMonoidShift expInt2 hP0 hPadd hQ2 hQ1 (1, 0) (1 : k) hu
  let sV : RLin M2 M1 := subMonoidShift expInt2 hP0 hPadd hQ2 hQ1 (0, 1) (1 : k) hv
  let sI : RLin M2 M1 := subMonoidShift expInt2 hP0 hPadd hQ2 hQ1 (0, 0) (1 : k) (fun e he => by
    have h0 : expInt2.esub e (0, 0) = e := by rcases e with ⟨a, b⟩; exact Prod.ext (by change a + -0 = a; omega) (by change b + -0 = b; omega)
    rw [h0]; exact h1 e he)
  { toFun := fun a =>
      (M1.neg (M1.add (sU.toFun a.2.2) (sV.toFun a.2.1)),
       M1.sub (sI.toFun a.2.2) (sV.toFun a.1),
       M1.add (sI.toFun a.2.1) (sU.toFun a.1))
    map_add := fun ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change M1.neg (M1.add (sU.toFun (M2.add a3 b3)) (sV.toFun (M2.add a2 b2))) =
          M1.add (M1.neg (M1.add (sU.toFun a3) (sV.toFun a2))) (M1.neg (M1.add (sU.toFun b3) (sV.toFun b2)))
        rw [sU.map_add, sV.map_add, rm_add4, rm_neg_add]
      · change M1.sub (sI.toFun (M2.add a3 b3)) (sV.toFun (M2.add a1 b1)) =
          M1.add (M1.sub (sI.toFun a3) (sV.toFun a1)) (M1.sub (sI.toFun b3) (sV.toFun b1))
        rw [sI.map_add, sV.map_add, rm_sub_add_distrib]
      · change M1.add (sI.toFun (M2.add a2 b2)) (sU.toFun (M2.add a1 b1)) =
          M1.add (M1.add (sI.toFun a2) (sU.toFun a1)) (M1.add (sI.toFun b2) (sU.toFun b1))
        rw [sI.map_add, sU.map_add, rm_add4]
    map_smul := fun r ⟨a1, a2, a3⟩ => by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change M1.neg (M1.add (sU.toFun (M2.smul r a3)) (sV.toFun (M2.smul r a2))) =
          M1.smul r (M1.neg (M1.add (sU.toFun a3) (sV.toFun a2)))
        rw [sU.map_smul, sV.map_smul, ← M1.smul_add, ← rm_smul_neg]
      · change M1.sub (sI.toFun (M2.smul r a3)) (sV.toFun (M2.smul r a1)) =
          M1.smul r (M1.sub (sI.toFun a3) (sV.toFun a1))
        rw [sI.map_smul, sV.map_smul, ← rm_smul_sub]
      · change M1.add (sI.toFun (M2.smul r a2)) (sU.toFun (M2.smul r a1)) =
          M1.smul r (M1.add (sI.toFun a2) (sU.toFun a1))
        rw [sI.map_smul, sU.map_smul, ← M1.smul_add] }

/-- Generic Koszul inclusion `ι(c) = (c, -u·c, v·c)` from `𝒪(-3)` to `𝒪(-2)³`. -/
private def mkKoszulIota {k : Type} [Field k]
    {P Q3 Q2 : Int × Int → Bool}
    (hP0 : P expInt2.e0 = true) (hPadd : ∀ a b, P a = true → P b = true → P (expInt2.eadd a b) = true)
    (hQ3 : ∀ a b, P a = true → Q3 b = true → Q3 (expInt2.eadd a b) = true)
    (hQ2 : ∀ a b, P a = true → Q2 b = true → Q2 (expInt2.eadd a b) = true)
    (hu : ∀ e, Q2 e = false → Q3 (expInt2.esub e (1, 0)) = false)
    (hv : ∀ e, Q2 e = false → Q3 (expInt2.esub e (0, 1)) = false)
    (h1 : ∀ e, Q2 e = false → Q3 e = false) :
    letI : CommRing (SubMonoidRing k expInt2 P) := subMonoidCommRing k expInt2 P hP0 hPadd
    let M3 := subMonoidMod k expInt2 P Q3 hP0 hPadd hQ3
    let M2 := subMonoidMod k expInt2 P Q2 hP0 hPadd hQ2
    RLin M3 (prod3Mod M2 M2 M2) :=
  letI : CommRing (SubMonoidRing k expInt2 P) := subMonoidCommRing k expInt2 P hP0 hPadd
  let M3 := subMonoidMod k expInt2 P Q3 hP0 hPadd hQ3
  let M2 := subMonoidMod k expInt2 P Q2 hP0 hPadd hQ2
  let sI : RLin M3 M2 := subMonoidShift expInt2 hP0 hPadd hQ3 hQ2 (0, 0) (1 : k) (fun e he => by
    have h0 : expInt2.esub e (0, 0) = e := by rcases e with ⟨a, b⟩; exact Prod.ext (by change a + -0 = a; omega) (by change b + -0 = b; omega)
    rw [h0]; exact h1 e he)
  let sNegU : RLin M3 M2 := subMonoidShift expInt2 hP0 hPadd hQ3 hQ2 (1, 0) (-1 : k) hu
  let sV : RLin M3 M2 := subMonoidShift expInt2 hP0 hPadd hQ3 hQ2 (0, 1) (1 : k) hv
  { toFun := fun c => (sI.toFun c, sNegU.toFun c, sV.toFun c)
    map_add := fun x y => Prod.ext (sI.map_add x y) (Prod.ext (sNegU.map_add x y) (sV.map_add x y))
    map_smul := fun r x => Prod.ext (sI.map_smul r x) (Prod.ext (sNegU.map_smul r x) (sV.map_smul r x)) }

/-- Generic restriction `SemiLin` between `subMonoidMod`s induced by `P ⊆ P'` and `Q ⊆ Q'`. -/
private def subMonoidSemiIncl {k E : Type} [Field k] (G : ExpGrp E)
    {P P' Q Q' : E → Bool}
    (hP0 : P G.e0 = true) (hPadd : ∀ a b, P a = true → P b = true → P (G.eadd a b) = true)
    (hP0' : P' G.e0 = true) (hPadd' : ∀ a b, P' a = true → P' b = true → P' (G.eadd a b) = true)
    (hPQ : ∀ a b, P a = true → Q b = true → Q (G.eadd a b) = true)
    (hPQ' : ∀ a b, P' a = true → Q' b = true → Q' (G.eadd a b) = true)
    (hPP : ∀ e, P e = true → P' e = true)
    (hQQ : ∀ e, Q' e = false → Q e = false) :
    letI : CommRing (SubMonoidRing k G P) := subMonoidCommRing k G P hP0 hPadd
    letI : CommRing (SubMonoidRing k G P') := subMonoidCommRing k G P' hP0' hPadd'
    SemiLin (subMonoidRingIncl (k := k) G hP0 hPadd hP0' hPadd' hPP)
      (subMonoidMod k G P Q hP0 hPadd hPQ)
      (subMonoidMod k G P' Q' hP0' hPadd' hPQ') :=
  letI : CommRing (SubMonoidRing k G P) := subMonoidCommRing k G P hP0 hPadd
  letI : CommRing (SubMonoidRing k G P') := subMonoidCommRing k G P' hP0' hPadd'
  { toFun := fun x => ⟨x.1, fun e he => x.2 e (hQQ e he)⟩
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl }

private def prod3SemiLin {R S : Type} [CommRing R] [CommRing S] {ρ : RingMap R S}
    {M1 M2 M3 : RingMod R} {N1 N2 N3 : RingMod S}
    (f1 : SemiLin ρ M1 N1) (f2 : SemiLin ρ M2 N2) (f3 : SemiLin ρ M3 N3) :
    SemiLin ρ (prod3Mod M1 M2 M3) (prod3Mod N1 N2 N3) where
  toFun := fun ⟨x, y, z⟩ => (f1.toFun x, f2.toFun y, f3.toFun z)
  map_add := fun ⟨x1, y1, z1⟩ ⟨x2, y2, z2⟩ =>
    Prod.ext (f1.map_add x1 x2) (Prod.ext (f2.map_add y1 y2) (f3.map_add z1 z2))
  map_smul := fun r ⟨x, y, z⟩ =>
    Prod.ext (f1.map_smul r x) (Prod.ext (f2.map_smul r y) (f3.map_smul r z))

private lemma koszul_d_comp_iota_coeff {k : Type} [Field k] (c : MonoidAlg k expInt2) :
    maNeg (maAdd (maMul (maMonomial expInt2 (1, 0) 1) (maMul (maMonomial expInt2 (0, 1) 1) c))
      (maMul (maMonomial expInt2 (0, 1) 1) (maMul (maMonomial expInt2 (1, 0) (-1)) c))) = maZero expInt2 ∧
    maAdd (maMul (maMonomial expInt2 (0, 0) 1) (maMul (maMonomial expInt2 (0, 1) 1) c))
      (maNeg (maMul (maMonomial expInt2 (0, 1) 1) (maMul (maMonomial expInt2 (0, 0) 1) c))) = maZero expInt2 ∧
    maAdd (maMul (maMonomial expInt2 (0, 0) 1) (maMul (maMonomial expInt2 (1, 0) (-1)) c))
      (maMul (maMonomial expInt2 (1, 0) 1) (maMul (maMonomial expInt2 (0, 0) 1) c)) = maZero expInt2 := by
  refine ⟨maExt fun ⟨a, b⟩ => ?_, maExt fun ⟨a, b⟩ => ?_, maExt fun ⟨a, b⟩ => ?_⟩
  · rw [maCoeff_neg, maCoeff_add, maCoeff_mul_monomial, maCoeff_mul_monomial,
      maCoeff_mul_monomial, maCoeff_mul_monomial, maCoeff_zero]
    have hsub : expInt2.esub (expInt2.esub (a, b) (1, 0)) (0, 1) =
        expInt2.esub (expInt2.esub (a, b) (0, 1)) (1, 0) :=
      Prod.ext (by change (a + -1) + -0 = (a + -0) + -1; omega)
               (by change (b + -0) + -1 = (b + -1) + -0; omega)
    rw [hsub, one_mul, one_mul, one_mul, neg_one_mul, add_comm, neg_add_cancel, neg_zero]
  · rw [maCoeff_add, maCoeff_neg, maCoeff_mul_monomial, maCoeff_mul_monomial,
      maCoeff_mul_monomial, maCoeff_mul_monomial, maCoeff_zero]
    have hsub : expInt2.esub (expInt2.esub (a, b) (0, 0)) (0, 1) =
        expInt2.esub (expInt2.esub (a, b) (0, 1)) (0, 0) :=
      Prod.ext (by change (a + -0) + -0 = (a + -0) + -0; omega)
               (by change (b + -0) + -1 = (b + -1) + -0; omega)
    rw [hsub, one_mul, one_mul, add_comm, neg_add_cancel]
  · rw [maCoeff_add, maCoeff_mul_monomial, maCoeff_mul_monomial,
      maCoeff_mul_monomial, maCoeff_mul_monomial, maCoeff_zero]
    have hsub : expInt2.esub (expInt2.esub (a, b) (0, 0)) (1, 0) =
        expInt2.esub (expInt2.esub (a, b) (1, 0)) (0, 0) :=
      Prod.ext (by change (a + -0) + -1 = (a + -1) + -0; omega)
               (by change (b + -0) + -0 = (b + -0) + -0; omega)
    rw [hsub, one_mul, one_mul, one_mul, neg_one_mul, neg_add_cancel]

private def p2Diff0 (k : Type) [Field k] :
    RLin (prod3Mod (p2O_U0 k) (p2O_U0 k) (p2O_U0 k)) (prod3Mod (p2O_U0 k) (p2O_U0 k) (p2O_U0 k)) :=
  mkKoszulDiff p2P0_zero p2P0_add p2P0_add p2P0_add
    (fun ⟨a, b⟩ h => by change decide (0 ≤ a + -1 ∧ 0 ≤ b + -0) = false; simp only [p2P0, decide_eq_false_iff_not] at h ⊢; omega)
    (fun ⟨a, b⟩ h => by change decide (0 ≤ a + -0 ∧ 0 ≤ b + -1) = false; simp only [p2P0, decide_eq_false_iff_not] at h ⊢; omega)
    (fun _ h => h)

private def p2Diff1 (k : Type) [Field k] :
    RLin (prod3Mod (p2O_U1 k (-2)) (p2O_U1 k (-2)) (p2O_U1 k (-2)))
         (prod3Mod (p2O_U1 k (-1)) (p2O_U1 k (-1)) (p2O_U1 k (-1))) :=
  mkKoszulDiff p2P1_zero p2P1_add (p2O1_mul (-2)) (p2O1_mul (-1))
    (fun ⟨a, b⟩ h => by change decide (0 ≤ b + -0 ∧ (a + -1) + (b + -0) ≤ -2) = false; simp only [p2O1Pred, decide_eq_false_iff_not] at h ⊢; omega)
    (fun ⟨a, b⟩ h => by change decide (0 ≤ b + -1 ∧ (a + -0) + (b + -1) ≤ -2) = false; simp only [p2O1Pred, decide_eq_false_iff_not] at h ⊢; omega)
    (fun ⟨a, b⟩ h => by simp only [p2O1Pred, decide_eq_false_iff_not] at h ⊢; omega)

private def p2Diff2 (k : Type) [Field k] :
    RLin (prod3Mod (p2O_U2 k (-2)) (p2O_U2 k (-2)) (p2O_U2 k (-2)))
         (prod3Mod (p2O_U2 k (-1)) (p2O_U2 k (-1)) (p2O_U2 k (-1))) :=
  mkKoszulDiff p2P2_zero p2P2_add (p2O2_mul (-2)) (p2O2_mul (-1))
    (fun ⟨a, b⟩ h => by change decide (0 ≤ a + -1 ∧ (a + -1) + (b + -0) ≤ -2) = false; simp only [p2O2Pred, decide_eq_false_iff_not] at h ⊢; omega)
    (fun ⟨a, b⟩ h => by change decide (0 ≤ a + -0 ∧ (a + -0) + (b + -1) ≤ -2) = false; simp only [p2O2Pred, decide_eq_false_iff_not] at h ⊢; omega)
    (fun ⟨a, b⟩ h => by simp only [p2O2Pred, decide_eq_false_iff_not] at h ⊢; omega)

private def p2Diff01 (k : Type) [Field k] :
    RLin (prod3Mod (p2O_U01 k) (p2O_U01 k) (p2O_U01 k)) (prod3Mod (p2O_U01 k) (p2O_U01 k) (p2O_U01 k)) :=
  mkKoszulDiff p2P01_zero p2P01_add p2P01_add p2P01_add
    (fun ⟨_, b⟩ h => by change decide (0 ≤ b + -0) = false; simp only [p2P01, decide_eq_false_iff_not] at h ⊢; omega)
    (fun ⟨_, b⟩ h => by change decide (0 ≤ b + -1) = false; simp only [p2P01, decide_eq_false_iff_not] at h ⊢; omega)
    (fun _ h => h)

private def p2Diff02 (k : Type) [Field k] :
    RLin (prod3Mod (p2O_U02 k) (p2O_U02 k) (p2O_U02 k)) (prod3Mod (p2O_U02 k) (p2O_U02 k) (p2O_U02 k)) :=
  mkKoszulDiff p2P02_zero p2P02_add p2P02_add p2P02_add
    (fun ⟨a, _⟩ h => by change decide (0 ≤ a + -1) = false; simp only [p2P02, decide_eq_false_iff_not] at h ⊢; omega)
    (fun ⟨a, _⟩ h => by change decide (0 ≤ a + -0) = false; simp only [p2P02, decide_eq_false_iff_not] at h ⊢; omega)
    (fun _ h => h)

private def p2Diff12 (k : Type) [Field k] :
    RLin (prod3Mod (p2O_U12 k (-2)) (p2O_U12 k (-2)) (p2O_U12 k (-2)))
         (prod3Mod (p2O_U12 k (-1)) (p2O_U12 k (-1)) (p2O_U12 k (-1))) :=
  mkKoszulDiff p2P12_zero p2P12_add (p2O12_mul (-2)) (p2O12_mul (-1))
    (fun ⟨a, b⟩ h => by change decide ((a + -1) + (b + -0) ≤ -2) = false; simp only [p2O12Pred, decide_eq_false_iff_not] at h ⊢; omega)
    (fun ⟨a, b⟩ h => by change decide ((a + -0) + (b + -1) ≤ -2) = false; simp only [p2O12Pred, decide_eq_false_iff_not] at h ⊢; omega)
    (fun ⟨a, b⟩ h => by simp only [p2O12Pred, decide_eq_false_iff_not] at h ⊢; omega)

private def p2Diff012 (k : Type) [Field k] :
    RLin (prod3Mod (p2O_U012 k) (p2O_U012 k) (p2O_U012 k)) (prod3Mod (p2O_U012 k) (p2O_U012 k) (p2O_U012 k)) :=
  mkKoszulDiff p2P012_zero p2P012_add p2P012_add p2P012_add
    (fun _ h => Bool.noConfusion h) (fun _ h => Bool.noConfusion h) (fun _ h => h)

/-- The truncated Koszul complex `E = [𝒪(-2)³ → 𝒪(-1)³]` on `ℙ²_k`. -/
private def p2E (k : Type) [Field k] : Cover3Complex (P2Cover k) where
  U0 := twoTermComplex _ _ (p2Diff0 k)
  U1 := twoTermComplex _ _ (p2Diff1 k)
  U2 := twoTermComplex _ _ (p2Diff2 k)
  U01 := twoTermComplex _ _ (p2Diff01 k)
  U02 := twoTermComplex _ _ (p2Diff02 k)
  U12 := twoTermComplex _ _ (p2Diff12 k)
  U012 := twoTermComplex _ _ (p2Diff012 k)
  r0_01 :=
    let f := subMonoidSemiIncl (k := k) expInt2 p2P0_zero p2P0_add p2P01_zero p2P01_add p2P0_add p2P01_add
      (fun ⟨a, b⟩ h => by simp only [p2P0, p2P01, decide_eq_true_eq] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2P0, p2P01, decide_eq_false_iff_not] at h ⊢; omega)
    twoTermSemiMap (prod3SemiLin f f f) (prod3SemiLin f f f) (fun _ => rfl)
  r1_01 :=
    let f2 := subMonoidSemiIncl (k := k) expInt2 p2P1_zero p2P1_add p2P01_zero p2P01_add (p2O1_mul (-2)) p2P01_add
      (fun ⟨a, b⟩ h => by simp only [p2P1, p2P01, decide_eq_true_eq] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2O1Pred, p2P01, decide_eq_false_iff_not] at h ⊢; omega)
    let f1 := subMonoidSemiIncl (k := k) expInt2 p2P1_zero p2P1_add p2P01_zero p2P01_add (p2O1_mul (-1)) p2P01_add
      (fun ⟨a, b⟩ h => by simp only [p2P1, p2P01, decide_eq_true_eq] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2O1Pred, p2P01, decide_eq_false_iff_not] at h ⊢; omega)
    twoTermSemiMap (prod3SemiLin f2 f2 f2) (prod3SemiLin f1 f1 f1) (fun _ => rfl)
  r0_02 :=
    let f := subMonoidSemiIncl (k := k) expInt2 p2P0_zero p2P0_add p2P02_zero p2P02_add p2P0_add p2P02_add
      (fun ⟨a, b⟩ h => by simp only [p2P0, p2P02, decide_eq_true_eq] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2P0, p2P02, decide_eq_false_iff_not] at h ⊢; omega)
    twoTermSemiMap (prod3SemiLin f f f) (prod3SemiLin f f f) (fun _ => rfl)
  r2_02 :=
    let f2 := subMonoidSemiIncl (k := k) expInt2 p2P2_zero p2P2_add p2P02_zero p2P02_add (p2O2_mul (-2)) p2P02_add
      (fun ⟨a, b⟩ h => by simp only [p2P2, p2P02, decide_eq_true_eq] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2O2Pred, p2P02, decide_eq_false_iff_not] at h ⊢; omega)
    let f1 := subMonoidSemiIncl (k := k) expInt2 p2P2_zero p2P2_add p2P02_zero p2P02_add (p2O2_mul (-1)) p2P02_add
      (fun ⟨a, b⟩ h => by simp only [p2P2, p2P02, decide_eq_true_eq] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2O2Pred, p2P02, decide_eq_false_iff_not] at h ⊢; omega)
    twoTermSemiMap (prod3SemiLin f2 f2 f2) (prod3SemiLin f1 f1 f1) (fun _ => rfl)
  r1_12 :=
    let f2 := subMonoidSemiIncl (k := k) expInt2 p2P1_zero p2P1_add p2P12_zero p2P12_add (p2O1_mul (-2)) (p2O12_mul (-2))
      (fun ⟨a, b⟩ h => by simp only [p2P1, p2P12, decide_eq_true_eq] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2O1Pred, p2O12Pred, decide_eq_false_iff_not] at h ⊢; omega)
    let f1 := subMonoidSemiIncl (k := k) expInt2 p2P1_zero p2P1_add p2P12_zero p2P12_add (p2O1_mul (-1)) (p2O12_mul (-1))
      (fun ⟨a, b⟩ h => by simp only [p2P1, p2P12, decide_eq_true_eq] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2O1Pred, p2O12Pred, decide_eq_false_iff_not] at h ⊢; omega)
    twoTermSemiMap (prod3SemiLin f2 f2 f2) (prod3SemiLin f1 f1 f1) (fun _ => rfl)
  r2_12 :=
    let f2 := subMonoidSemiIncl (k := k) expInt2 p2P2_zero p2P2_add p2P12_zero p2P12_add (p2O2_mul (-2)) (p2O12_mul (-2))
      (fun ⟨a, b⟩ h => by simp only [p2P2, p2P12, decide_eq_true_eq] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2O2Pred, p2O12Pred, decide_eq_false_iff_not] at h ⊢; omega)
    let f1 := subMonoidSemiIncl (k := k) expInt2 p2P2_zero p2P2_add p2P12_zero p2P12_add (p2O2_mul (-1)) (p2O12_mul (-1))
      (fun ⟨a, b⟩ h => by simp only [p2P2, p2P12, decide_eq_true_eq] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2O2Pred, p2O12Pred, decide_eq_false_iff_not] at h ⊢; omega)
    twoTermSemiMap (prod3SemiLin f2 f2 f2) (prod3SemiLin f1 f1 f1) (fun _ => rfl)
  r01_012 :=
    let f := subMonoidSemiIncl (k := k) expInt2 p2P01_zero p2P01_add p2P012_zero p2P012_add p2P01_add p2P012_add
      (fun _ _ => rfl) (fun _ h => Bool.noConfusion h)
    twoTermSemiMap (prod3SemiLin f f f) (prod3SemiLin f f f) (fun _ => rfl)
  r02_012 :=
    let f := subMonoidSemiIncl (k := k) expInt2 p2P02_zero p2P02_add p2P012_zero p2P012_add p2P02_add p2P012_add
      (fun _ _ => rfl) (fun _ h => Bool.noConfusion h)
    twoTermSemiMap (prod3SemiLin f f f) (prod3SemiLin f f f) (fun _ => rfl)
  r12_012 :=
    let f2 := subMonoidSemiIncl (k := k) expInt2 p2P12_zero p2P12_add p2P012_zero p2P012_add (p2O12_mul (-2)) p2P012_add
      (fun _ _ => rfl) (fun _ h => Bool.noConfusion h)
    let f1 := subMonoidSemiIncl (k := k) expInt2 p2P12_zero p2P12_add p2P012_zero p2P012_add (p2O12_mul (-1)) p2P012_add
      (fun _ _ => rfl) (fun _ h => Bool.noConfusion h)
    twoTermSemiMap (prod3SemiLin f2 f2 f2) (prod3SemiLin f1 f1 f1) (fun _ => rfl)
  comm_0 := fun n x => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact twoTermComplex_subsingleton h1 h0 _ _
  comm_1 := fun n x => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact twoTermComplex_subsingleton h1 h0 _ _
  comm_2 := fun n x => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact twoTermComplex_subsingleton h1 h0 _ _

/-- The shifted line bundle `F = 𝒪(-3)[1]` on `ℙ²_k`. -/
private def p2F (k : Type) [Field k] : Cover3Complex (P2Cover k) where
  U0 := shift1Complex (p2O_U0 k)
  U1 := shift1Complex (p2O_U1 k (-3))
  U2 := shift1Complex (p2O_U2 k (-3))
  U01 := shift1Complex (p2O_U01 k)
  U02 := shift1Complex (p2O_U02 k)
  U12 := shift1Complex (p2O_U12 k (-3))
  U012 := shift1Complex (p2O_U012 k)
  r0_01 := twoTermSemiMap
    (subMonoidSemiIncl (k := k) expInt2 p2P0_zero p2P0_add p2P01_zero p2P01_add p2P0_add p2P01_add
      (fun ⟨a, b⟩ h => by simp only [p2P0, p2P01, decide_eq_true_eq] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2P0, p2P01, decide_eq_false_iff_not] at h ⊢; omega))
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)
  r1_01 := twoTermSemiMap
    (subMonoidSemiIncl (k := k) expInt2 p2P1_zero p2P1_add p2P01_zero p2P01_add (p2O1_mul (-3)) p2P01_add
      (fun ⟨a, b⟩ h => by simp only [p2P1, p2P01, decide_eq_true_eq] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2O1Pred, p2P01, decide_eq_false_iff_not] at h ⊢; omega))
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)
  r0_02 := twoTermSemiMap
    (subMonoidSemiIncl (k := k) expInt2 p2P0_zero p2P0_add p2P02_zero p2P02_add p2P0_add p2P02_add
      (fun ⟨a, b⟩ h => by simp only [p2P0, p2P02, decide_eq_true_eq] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2P0, p2P02, decide_eq_false_iff_not] at h ⊢; omega))
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)
  r2_02 := twoTermSemiMap
    (subMonoidSemiIncl (k := k) expInt2 p2P2_zero p2P2_add p2P02_zero p2P02_add (p2O2_mul (-3)) p2P02_add
      (fun ⟨a, b⟩ h => by simp only [p2P2, p2P02, decide_eq_true_eq] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2O2Pred, p2P02, decide_eq_false_iff_not] at h ⊢; omega))
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)
  r1_12 := twoTermSemiMap
    (subMonoidSemiIncl (k := k) expInt2 p2P1_zero p2P1_add p2P12_zero p2P12_add (p2O1_mul (-3)) (p2O12_mul (-3))
      (fun ⟨a, b⟩ h => by simp only [p2P1, p2P12, decide_eq_true_eq] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2O1Pred, p2O12Pred, decide_eq_false_iff_not] at h ⊢; omega))
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)
  r2_12 := twoTermSemiMap
    (subMonoidSemiIncl (k := k) expInt2 p2P2_zero p2P2_add p2P12_zero p2P12_add (p2O2_mul (-3)) (p2O12_mul (-3))
      (fun ⟨a, b⟩ h => by simp only [p2P2, p2P12, decide_eq_true_eq] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2O2Pred, p2O12Pred, decide_eq_false_iff_not] at h ⊢; omega))
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)
  r01_012 := twoTermSemiMap
    (subMonoidSemiIncl (k := k) expInt2 p2P01_zero p2P01_add p2P012_zero p2P012_add p2P01_add p2P012_add
      (fun _ _ => rfl) (fun _ h => Bool.noConfusion h))
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)
  r02_012 := twoTermSemiMap
    (subMonoidSemiIncl (k := k) expInt2 p2P02_zero p2P02_add p2P012_zero p2P012_add p2P02_add p2P012_add
      (fun _ _ => rfl) (fun _ h => Bool.noConfusion h))
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)
  r12_012 := twoTermSemiMap
    (subMonoidSemiIncl (k := k) expInt2 p2P12_zero p2P12_add p2P012_zero p2P012_add (p2O12_mul (-3)) p2P012_add
      (fun _ _ => rfl) (fun _ h => Bool.noConfusion h))
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)
  comm_0 := fun n x => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · exact shift1Complex_subsingleton h1 _ _
  comm_1 := fun n x => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · exact shift1Complex_subsingleton h1 _ _
  comm_2 := fun n x => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · exact shift1Complex_subsingleton h1 _ _

private lemma p2E_isBLF (k : Type) [Field k] : (p2E k).IsBoundedLocallyFree :=
  ⟨twoTermComplex_isBoundedFree _ (prod3Mod_isFree (p2O_U0_free k) (p2O_U0_free k) (p2O_U0_free k))
     (prod3Mod_isFree (p2O_U0_free k) (p2O_U0_free k) (p2O_U0_free k)),
   twoTermComplex_isBoundedFree _ (prod3Mod_isFree (p2O_U1_free k (-2)) (p2O_U1_free k (-2)) (p2O_U1_free k (-2)))
     (prod3Mod_isFree (p2O_U1_free k (-1)) (p2O_U1_free k (-1)) (p2O_U1_free k (-1))),
   twoTermComplex_isBoundedFree _ (prod3Mod_isFree (p2O_U2_free k (-2)) (p2O_U2_free k (-2)) (p2O_U2_free k (-2)))
     (prod3Mod_isFree (p2O_U2_free k (-1)) (p2O_U2_free k (-1)) (p2O_U2_free k (-1))),
   twoTermComplex_isBoundedFree _ (prod3Mod_isFree (p2O_U01_free k) (p2O_U01_free k) (p2O_U01_free k))
     (prod3Mod_isFree (p2O_U01_free k) (p2O_U01_free k) (p2O_U01_free k)),
   twoTermComplex_isBoundedFree _ (prod3Mod_isFree (p2O_U02_free k) (p2O_U02_free k) (p2O_U02_free k))
     (prod3Mod_isFree (p2O_U02_free k) (p2O_U02_free k) (p2O_U02_free k)),
   twoTermComplex_isBoundedFree _ (prod3Mod_isFree (p2O_U12_free k (-2)) (p2O_U12_free k (-2)) (p2O_U12_free k (-2)))
     (prod3Mod_isFree (p2O_U12_free k (-1)) (p2O_U12_free k (-1)) (p2O_U12_free k (-1))),
   twoTermComplex_isBoundedFree _ (prod3Mod_isFree (p2O_U012_free k) (p2O_U012_free k) (p2O_U012_free k))
     (prod3Mod_isFree (p2O_U012_free k) (p2O_U012_free k) (p2O_U012_free k))⟩

private lemma p2F_isBLF (k : Type) [Field k] : (p2F k).IsBoundedLocallyFree :=
  ⟨twoTermComplex_isBoundedFree _ (p2O_U0_free k) (zeroMod_isFree _),
   twoTermComplex_isBoundedFree _ (p2O_U1_free k (-3)) (zeroMod_isFree _),
   twoTermComplex_isBoundedFree _ (p2O_U2_free k (-3)) (zeroMod_isFree _),
   twoTermComplex_isBoundedFree _ (p2O_U01_free k) (zeroMod_isFree _),
   twoTermComplex_isBoundedFree _ (p2O_U02_free k) (zeroMod_isFree _),
   twoTermComplex_isBoundedFree _ (p2O_U12_free k (-3)) (zeroMod_isFree _),
   twoTermComplex_isBoundedFree _ (p2O_U012_free k) (zeroMod_isFree _)⟩

/-- The global Koszul inclusion `ι : F = 𝒪(-3)[1] → E = [𝒪(-2)³ → 𝒪(-1)³]`. -/
private def p2Iota (k : Type) [Field k] : Cover3Mor (p2F k) (p2E k) where
  m0 := twoTermChainMap
    (mkKoszulIota p2P0_zero p2P0_add p2P0_add p2P0_add
      (fun ⟨a, b⟩ h => by change decide (0 ≤ a + -1 ∧ 0 ≤ b + -0) = false; simp only [p2P0, decide_eq_false_iff_not] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by change decide (0 ≤ a + -0 ∧ 0 ≤ b + -1) = false; simp only [p2P0, decide_eq_false_iff_not] at h ⊢; omega)
      (fun _ h => h))
    ⟨fun _ => (prod3Mod (p2O_U0 k) (p2O_U0 k) (p2O_U0 k)).zero,
     fun _ _ => ((prod3Mod (p2O_U0 k) (p2O_U0 k) (p2O_U0 k)).zero_add _).symm,
     fun r _ => (rm_smul_zero _ r).symm⟩
    (fun c => by
      rcases koszul_d_comp_iota_coeff c.1 with ⟨h1, h2, h3⟩
      exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3)))
  m1 := twoTermChainMap
    (mkKoszulIota p2P1_zero p2P1_add (p2O1_mul (-3)) (p2O1_mul (-2))
      (fun ⟨a, b⟩ h => by change decide (0 ≤ b + -0 ∧ (a + -1) + (b + -0) ≤ -3) = false; simp only [p2O1Pred, decide_eq_false_iff_not] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by change decide (0 ≤ b + -1 ∧ (a + -0) + (b + -1) ≤ -3) = false; simp only [p2O1Pred, decide_eq_false_iff_not] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2O1Pred, decide_eq_false_iff_not] at h ⊢; omega))
    ⟨fun _ => (prod3Mod (p2O_U1 k (-1)) (p2O_U1 k (-1)) (p2O_U1 k (-1))).zero,
     fun _ _ => ((prod3Mod (p2O_U1 k (-1)) (p2O_U1 k (-1)) (p2O_U1 k (-1))).zero_add _).symm,
     fun r _ => (rm_smul_zero _ r).symm⟩
    (fun c => by
      rcases koszul_d_comp_iota_coeff c.1 with ⟨h1, h2, h3⟩
      exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3)))
  m2 := twoTermChainMap
    (mkKoszulIota p2P2_zero p2P2_add (p2O2_mul (-3)) (p2O2_mul (-2))
      (fun ⟨a, b⟩ h => by change decide (0 ≤ a + -1 ∧ (a + -1) + (b + -0) ≤ -3) = false; simp only [p2O2Pred, decide_eq_false_iff_not] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by change decide (0 ≤ a + -0 ∧ (a + -0) + (b + -1) ≤ -3) = false; simp only [p2O2Pred, decide_eq_false_iff_not] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2O2Pred, decide_eq_false_iff_not] at h ⊢; omega))
    ⟨fun _ => (prod3Mod (p2O_U2 k (-1)) (p2O_U2 k (-1)) (p2O_U2 k (-1))).zero,
     fun _ _ => ((prod3Mod (p2O_U2 k (-1)) (p2O_U2 k (-1)) (p2O_U2 k (-1))).zero_add _).symm,
     fun r _ => (rm_smul_zero _ r).symm⟩
    (fun c => by
      rcases koszul_d_comp_iota_coeff c.1 with ⟨h1, h2, h3⟩
      exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3)))
  m01 := twoTermChainMap
    (mkKoszulIota p2P01_zero p2P01_add p2P01_add p2P01_add
      (fun ⟨_, b⟩ h => by change decide (0 ≤ b + -0) = false; simp only [p2P01, decide_eq_false_iff_not] at h ⊢; omega)
      (fun ⟨_, b⟩ h => by change decide (0 ≤ b + -1) = false; simp only [p2P01, decide_eq_false_iff_not] at h ⊢; omega)
      (fun _ h => h))
    ⟨fun _ => (prod3Mod (p2O_U01 k) (p2O_U01 k) (p2O_U01 k)).zero,
     fun _ _ => ((prod3Mod (p2O_U01 k) (p2O_U01 k) (p2O_U01 k)).zero_add _).symm,
     fun r _ => (rm_smul_zero _ r).symm⟩
    (fun c => by
      rcases koszul_d_comp_iota_coeff c.1 with ⟨h1, h2, h3⟩
      exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3)))
  m02 := twoTermChainMap
    (mkKoszulIota p2P02_zero p2P02_add p2P02_add p2P02_add
      (fun ⟨a, _⟩ h => by change decide (0 ≤ a + -1) = false; simp only [p2P02, decide_eq_false_iff_not] at h ⊢; omega)
      (fun ⟨a, _⟩ h => by change decide (0 ≤ a + -0) = false; simp only [p2P02, decide_eq_false_iff_not] at h ⊢; omega)
      (fun _ h => h))
    ⟨fun _ => (prod3Mod (p2O_U02 k) (p2O_U02 k) (p2O_U02 k)).zero,
     fun _ _ => ((prod3Mod (p2O_U02 k) (p2O_U02 k) (p2O_U02 k)).zero_add _).symm,
     fun r _ => (rm_smul_zero _ r).symm⟩
    (fun c => by
      rcases koszul_d_comp_iota_coeff c.1 with ⟨h1, h2, h3⟩
      exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3)))
  m12 := twoTermChainMap
    (mkKoszulIota p2P12_zero p2P12_add (p2O12_mul (-3)) (p2O12_mul (-2))
      (fun ⟨a, b⟩ h => by change decide ((a + -1) + (b + -0) ≤ -3) = false; simp only [p2O12Pred, decide_eq_false_iff_not] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by change decide ((a + -0) + (b + -1) ≤ -3) = false; simp only [p2O12Pred, decide_eq_false_iff_not] at h ⊢; omega)
      (fun ⟨a, b⟩ h => by simp only [p2O12Pred, decide_eq_false_iff_not] at h ⊢; omega))
    ⟨fun _ => (prod3Mod (p2O_U12 k (-1)) (p2O_U12 k (-1)) (p2O_U12 k (-1))).zero,
     fun _ _ => ((prod3Mod (p2O_U12 k (-1)) (p2O_U12 k (-1)) (p2O_U12 k (-1))).zero_add _).symm,
     fun r _ => (rm_smul_zero _ r).symm⟩
    (fun c => by
      rcases koszul_d_comp_iota_coeff c.1 with ⟨h1, h2, h3⟩
      exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3)))
  m012 := twoTermChainMap
    (mkKoszulIota p2P012_zero p2P012_add p2P012_add p2P012_add
      (fun _ h => Bool.noConfusion h) (fun _ h => Bool.noConfusion h) (fun _ h => h))
    ⟨fun _ => (prod3Mod (p2O_U012 k) (p2O_U012 k) (p2O_U012 k)).zero,
     fun _ _ => ((prod3Mod (p2O_U012 k) (p2O_U012 k) (p2O_U012 k)).zero_add _).symm,
     fun r _ => (rm_smul_zero _ r).symm⟩
    (fun c => by
      rcases koszul_d_comp_iota_coeff c.1 with ⟨h1, h2, h3⟩
      exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3)))
  comm0_01 := fun n _ => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact twoTermComplex_subsingleton h1 h0 _ _
  comm1_01 := fun n _ => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact twoTermComplex_subsingleton h1 h0 _ _
  comm0_02 := fun n _ => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact twoTermComplex_subsingleton h1 h0 _ _
  comm2_02 := fun n _ => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact twoTermComplex_subsingleton h1 h0 _ _
  comm1_12 := fun n _ => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact twoTermComplex_subsingleton h1 h0 _ _
  comm2_12 := fun n _ => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact twoTermComplex_subsingleton h1 h0 _ _
  comm01_012 := fun n _ => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact twoTermComplex_subsingleton h1 h0 _ _
  comm02_012 := fun n _ => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact twoTermComplex_subsingleton h1 h0 _ _
  comm12_012 := fun n _ => by
    by_cases h1 : n = -1
    · subst h1; rfl
    · by_cases h0 : n = 0
      · subst h0; rfl
      · exact twoTermComplex_subsingleton h1 h0 _ _

/-- Local projection `φ₀(x, y, z) = x` on `U₀`. -/
private def p2Phi0 (k : Type) [Field k] : ChainMap (p2E k).U0 (p2F k).U0 :=
  twoTermChainMap
    ⟨fun t => t.1, fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)

/-- Local projection `φ₁(x, y, z) = -u⁻¹·y` on `U₁`. -/
private def p2Phi1 (k : Type) [Field k] : ChainMap (p2E k).U1 (p2F k).U1 :=
  let s : RLin (p2O_U1 k (-2)) (p2O_U1 k (-3)) :=
    subMonoidShift expInt2 p2P1_zero p2P1_add (p2O1_mul (-2)) (p2O1_mul (-3)) (-1, 0) (-1 : k)
      (fun ⟨a, b⟩ h => by change decide (0 ≤ b + -0 ∧ (a + -(-1)) + (b + -0) ≤ -2) = false; simp only [p2O1Pred, decide_eq_false_iff_not] at h ⊢; omega)
  twoTermChainMap
    ⟨fun t => s.toFun t.2.1, fun x y => s.map_add x.2.1 y.2.1, fun r x => s.map_smul r x.2.1⟩
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)

/-- Local projection `φ₂(x, y, z) = v⁻¹·z` on `U₂`. -/
private def p2Phi2 (k : Type) [Field k] : ChainMap (p2E k).U2 (p2F k).U2 :=
  let s : RLin (p2O_U2 k (-2)) (p2O_U2 k (-3)) :=
    subMonoidShift expInt2 p2P2_zero p2P2_add (p2O2_mul (-2)) (p2O2_mul (-3)) (0, -1) (1 : k)
      (fun ⟨a, b⟩ h => by change decide (0 ≤ a + -0 ∧ (a + -0) + (b + -(-1)) ≤ -2) = false; simp only [p2O2Pred, decide_eq_false_iff_not] at h ⊢; omega)
  twoTermChainMap
    ⟨fun t => s.toFun t.2.2, fun x y => s.map_add x.2.2 y.2.2, fun r x => s.map_smul r x.2.2⟩
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)

/-- Overlap maps `φ₀₁ = φ₀|_{U₀₁}`, `φ₀₂ = φ₀|_{U₀₂}`, `φ₁₂ = φ₁|_{U₁₂}`. -/
private def p2Phi01 (k : Type) [Field k] : ChainMap (p2E k).U01 (p2F k).U01 :=
  twoTermChainMap
    ⟨fun t => t.1, fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)

private def p2Phi02 (k : Type) [Field k] : ChainMap (p2E k).U02 (p2F k).U02 :=
  twoTermChainMap
    ⟨fun t => t.1, fun _ _ => rfl, fun _ _ => rfl⟩
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)

private def p2Phi12 (k : Type) [Field k] : ChainMap (p2E k).U12 (p2F k).U12 :=
  let s : RLin (p2O_U12 k (-2)) (p2O_U12 k (-3)) :=
    subMonoidShift expInt2 p2P12_zero p2P12_add (p2O12_mul (-2)) (p2O12_mul (-3)) (-1, 0) (-1 : k)
      (fun ⟨a, b⟩ h => by change decide ((a + -(-1)) + (b + -0) ≤ -2) = false; simp only [p2O12Pred, decide_eq_false_iff_not] at h ⊢; omega)
  twoTermChainMap
    ⟨fun t => s.toFun t.2.1, fun x y => s.map_add x.2.1 y.2.1, fun r x => s.map_smul r x.2.1⟩
    ⟨fun _ => (), fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => rfl)

/-- Helper: zero `SemiChainHomotopy` when two `SemiChainMap`s agree strictly. -/
private def semiHomRefl {R S : Type} [CommRing R] [CommRing S] {ρ : RingMap R S}
    {E : Complex R} {F : Complex S} {f g : SemiChainMap ρ E F}
    (hfg : ∀ n x, (f.f n).toFun x = (g.f n).toFun x) : SemiChainHomotopy f g where
  h := fun n =>
    { toFun := fun _ => (F.obj n).zero
      map_add := fun _ _ => ((F.obj n).zero_add _).symm
      map_smul := fun _ _ => (rm_smul_zero _ _).symm }
  homotopy := fun n x => by
    rw [hfg (n + 1) x, rm_sub_self, rlin_map_zero, (F.obj (n + 1)).add_zero]

/-- Helper: `SemiChainHomotopy` into `shift1Complex` from a degree `0 → -1` map `H`. -/
private def mkShift1SemiHom {R S : Type} [CommRing R] [CommRing S] {ρ : RingMap R S}
    {Mneg1 M0 : RingMod R} {dM : RLin Mneg1 M0} {N : RingMod S}
    {f g : SemiChainMap ρ (twoTermComplex Mneg1 M0 dM) (shift1Complex N)}
    (H : SemiLin ρ M0 N)
    (hdeg : ∀ x : ((twoTermComplex Mneg1 M0 dM).obj (-1)).Carrier,
      ((shift1Complex N).obj (-1)).sub ((f.f (-1)).toFun x) ((g.f (-1)).toFun x) =
        H.toFun ((dM.toFun : Mneg1.Carrier → M0.Carrier) x)) :
    SemiChainHomotopy f g where
  h := fun n =>
    if h1 : n = -1 then by subst h1; exact H
    else
      { toFun := fun _ => ((shift1Complex N).obj n).zero
        map_add := fun _ _ => (((shift1Complex N).obj n).zero_add _).symm
        map_smul := fun _ _ => (rm_smul_zero _ _).symm }
  homotopy := fun n x => by
    by_cases h1 : n = -2
    · subst h1
      have h0 := hdeg x
      exact h0.trans (((shift1Complex N).obj (-1)).zero_add _).symm
    · exact shift1Complex_subsingleton (by omega) _ _

/-- Coboundary witness `w ∈ (cech3 (p2E k)).obj 0` hitting `cech3Incl (p2E k) (-1) (ι(u⁻¹ v⁻¹))`. -/
private def p2WitnessW (k : Type) [Field k] : ((cech3 (p2E k)).obj 0).Carrier :=
  let m0 : (p2O_U0 k).Carrier := ⟨maMonomial expInt2 (0, 0) (-1), fun e h => by
    rw [maCoeff_monomial]
    cases expInt2.dec (0, 0) e with
    | isTrue ht => subst ht; exact Bool.noConfusion h
    | isFalse _ => rfl⟩
  let m1 : (p2O_U1 k (-1)).Carrier := ⟨maMonomial expInt2 (-1, 0) (-1), fun e h => by
    rw [maCoeff_monomial]
    cases expInt2.dec (-1, 0) e with
    | isTrue ht => subst ht; exact Bool.noConfusion h
    | isFalse _ => rfl⟩
  let m2 : (p2O_U2 k (-1)).Carrier := ⟨maMonomial expInt2 (0, -1) (-1), fun e h => by
    rw [maCoeff_monomial]
    cases expInt2.dec (0, -1) e with
    | isTrue ht => subst ht; exact Bool.noConfusion h
    | isFalse _ => rfl⟩
  let b01_z : (p2O_U01 k).Carrier := ⟨maMonomial expInt2 (-1, 0) (-1), fun e h => by
    rw [maCoeff_monomial]
    cases expInt2.dec (-1, 0) e with
    | isTrue ht => subst ht; exact Bool.noConfusion h
    | isFalse _ => rfl⟩
  let b02_y : (p2O_U02 k).Carrier := ⟨maMonomial expInt2 (0, -1) (-1), fun e h => by
    rw [maCoeff_monomial]
    cases expInt2.dec (0, -1) e with
    | isTrue ht => subst ht; exact Bool.noConfusion h
    | isFalse _ => rfl⟩
  let b12_x : (p2O_U12 k (-2)).Carrier := ⟨maMonomial expInt2 (-1, -1) (-1), fun e h => by
    rw [maCoeff_monomial]
    cases expInt2.dec (-1, -1) e with
    | isTrue ht => subst ht; exact Bool.noConfusion h
    | isFalse _ => rfl⟩
  let a0 : (prod3Mod (p2O_U0 k) (p2O_U0 k) (p2O_U0 k)).Carrier := (m0, (p2O_U0 k).zero, (p2O_U0 k).zero)
  let a1 : (prod3Mod (p2O_U1 k (-1)) (p2O_U1 k (-1)) (p2O_U1 k (-1))).Carrier :=
    ((p2O_U1 k (-1)).zero, m1, (p2O_U1 k (-1)).zero)
  let a2 : (prod3Mod (p2O_U2 k (-1)) (p2O_U2 k (-1)) (p2O_U2 k (-1))).Carrier :=
    ((p2O_U2 k (-1)).zero, (p2O_U2 k (-1)).zero, m2)
  let b01 : (prod3Mod (p2O_U01 k) (p2O_U01 k) (p2O_U01 k)).Carrier :=
    ((p2O_U01 k).zero, (p2O_U01 k).zero, b01_z)
  let b02 : (prod3Mod (p2O_U02 k) (p2O_U02 k) (p2O_U02 k)).Carrier :=
    ((p2O_U02 k).zero, b02_y, (p2O_U02 k).zero)
  let b12 : (prod3Mod (p2O_U12 k (-2)) (p2O_U12 k (-2)) (p2O_U12 k (-2))).Carrier :=
    (b12_x, (p2O_U12 k (-2)).zero, (p2O_U12 k (-2)).zero)
  ((a0, a1, b01), a2, (b02, b12, ()))

private def p2UVInv (k : Type) [Field k] : (p2O_U012 k).Carrier :=
  ⟨maMonomial expInt2 (-1, -1) 1, fun _ h => Bool.noConfusion h⟩

private lemma p2WitnessW_diff (k : Type) [Field k] :
    ((cech3 (p2E k)).d 0).toFun (p2WitnessW k) =
      (by omega : -1 + 2 = 0 + 1) ▸
        cech3Incl (p2E k) (-1) (((p2Iota k).m012.f (-1)).toFun (p2UVInv k)) := by
  have h1 : ∀ (a b : Int × Int) (c1 c2 : k),
      maMul (maMonomial expInt2 a c1) (maMonomial expInt2 b c2) =
        maMonomial expInt2 (expInt2.eadd a b) (c1 * c2) := by
    intro a b c1 c2
    apply maExt; intro e
    rw [maCoeff_mul_monomial, maCoeff_monomial, maCoeff_monomial]
    have hiff : b = expInt2.esub e a ↔ expInt2.eadd a b = e :=
      (expInt2.eadd_eq_iff a b e).symm
    cases expInt2.dec b (expInt2.esub e a) with
    | isTrue ht =>
      cases expInt2.dec (expInt2.eadd a b) e with
      | isTrue _ => rfl
      | isFalse hf => exact absurd (hiff.mp ht) hf
    | isFalse hf =>
      cases expInt2.dec (expInt2.eadd a b) e with
      | isTrue ht => exact absurd (hiff.mpr ht) hf
      | isFalse _ => exact mul_zero c1
  have hzero_mul : ∀ (a : Int × Int) (c : k),
      maMul (maMonomial expInt2 a c) (maZero expInt2) = maZero expInt2 := fun a c => by
    apply maExt; intro e; rw [maCoeff_mul_monomial, maCoeff_zero, mul_zero, maCoeff_zero]
  have hzero_add : ∀ (x : MonoidAlg k expInt2), maAdd (maZero expInt2) x = x := fun x =>
    maExt fun e => by rw [maCoeff_add, maCoeff_zero, zero_add]
  have hadd_zero : ∀ (x : MonoidAlg k expInt2), maAdd x (maZero expInt2) = x := fun x =>
    maExt fun e => by rw [maCoeff_add, maCoeff_zero, add_zero]
  have hneg_zero : maNeg (maZero (k := k) expInt2) = maZero expInt2 :=
    maExt fun e => by rw [maCoeff_neg, maCoeff_zero, neg_zero]
  have hneg_mon : ∀ (a : Int × Int) (c : k),
      maNeg (maMonomial expInt2 a c) = maMonomial expInt2 a (-c) := fun a c =>
    maExt fun e => by
      rw [maCoeff_neg, maCoeff_monomial, maCoeff_monomial]
      cases expInt2.dec a e with
      | isTrue _ => rfl
      | isFalse _ => exact neg_zero
  have hself_cancel : ∀ (a : Int × Int) (c : k),
      maAdd (maMonomial expInt2 a c) (maMonomial expInt2 a (-c)) = maZero expInt2 := fun a c =>
    maExt fun e => by
      rw [maCoeff_add, maCoeff_monomial, maCoeff_monomial, maCoeff_zero]
      cases expInt2.dec a e with
      | isTrue _ => rw [add_comm, neg_add_cancel]
      | isFalse _ => exact add_zero 0
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change maAdd (maAdd (maZero expInt2) (maNeg (maMonomial expInt2 (0, 0) (-1))))
        (maNeg (maNeg (maAdd (maMul (maMonomial expInt2 (1, 0) 1) (maMonomial expInt2 (-1, 0) (-1)))
          (maMul (maMonomial expInt2 (0, 1) 1) (maZero expInt2))))) = maZero expInt2
      rw [hzero_mul, hadd_zero, h1, hzero_add, hneg_mon, hneg_mon, hneg_mon, one_mul, neg_neg]
      exact hself_cancel (0, 0) 1
    · change maAdd (maAdd (maMonomial expInt2 (-1, 0) (-1)) (maNeg (maZero expInt2)))
        (maNeg (maAdd (maMul (maMonomial expInt2 (0, 0) 1) (maMonomial expInt2 (-1, 0) (-1)))
          (maNeg (maMul (maMonomial expInt2 (0, 1) 1) (maZero expInt2))))) = maZero expInt2
      rw [hzero_mul, hneg_zero, hadd_zero, hadd_zero, h1, hneg_mon, one_mul, neg_neg]
      have hcomm := hself_cancel (-1, 0) 1
      exact (maExt fun e => by rw [maCoeff_add, add_comm, ← maCoeff_add]; rfl).trans hcomm
    · change maAdd (maAdd (maZero expInt2) (maNeg (maZero expInt2)))
        (maNeg (maAdd (maMul (maMonomial expInt2 (0, 0) 1) (maZero expInt2))
          (maMul (maMonomial expInt2 (1, 0) 1) (maZero expInt2)))) = maZero expInt2
      rw [hzero_mul, hzero_mul, hneg_zero, hadd_zero, hneg_zero, hadd_zero]
  · refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change maAdd (maAdd (maZero expInt2) (maNeg (maMonomial expInt2 (0, 0) (-1))))
        (maNeg (maNeg (maAdd (maMul (maMonomial expInt2 (1, 0) 1) (maZero expInt2))
          (maMul (maMonomial expInt2 (0, 1) 1) (maMonomial expInt2 (0, -1) (-1)))))) = maZero expInt2
      rw [hzero_mul, hzero_add, hzero_add, h1, hneg_mon, hneg_mon, hneg_mon, one_mul, neg_neg]
      exact hself_cancel (0, 0) 1
    · change maAdd (maAdd (maZero expInt2) (maNeg (maZero expInt2)))
        (maNeg (maAdd (maMul (maMonomial expInt2 (0, 0) 1) (maZero expInt2))
          (maNeg (maMul (maMonomial expInt2 (0, 1) 1) (maZero expInt2))))) = maZero expInt2
      rw [hzero_mul, hzero_mul, hneg_zero, hadd_zero, hneg_zero, hadd_zero]
    · change maAdd (maAdd (maMonomial expInt2 (0, -1) (-1)) (maNeg (maZero expInt2)))
        (maNeg (maAdd (maMul (maMonomial expInt2 (0, 0) 1) (maMonomial expInt2 (0, -1) (-1)))
          (maMul (maMonomial expInt2 (1, 0) 1) (maZero expInt2)))) = maZero expInt2
      rw [hzero_mul, hneg_zero, hadd_zero, hadd_zero, h1, hneg_mon, one_mul, neg_neg]
      have hcomm := hself_cancel (0, -1) 1
      exact (maExt fun e => by rw [maCoeff_add, add_comm, ← maCoeff_add]; rfl).trans hcomm
  · refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change maAdd (maAdd (maZero expInt2) (maNeg (maZero expInt2)))
        (maNeg (maNeg (maAdd (maMul (maMonomial expInt2 (1, 0) 1) (maZero expInt2))
          (maMul (maMonomial expInt2 (0, 1) 1) (maZero expInt2))))) = maZero expInt2
      rw [hzero_mul, hzero_mul, hneg_zero, hadd_zero, hneg_zero, hneg_zero, hadd_zero]
    · change maAdd (maAdd (maZero expInt2) (maNeg (maMonomial expInt2 (-1, 0) (-1))))
        (maNeg (maAdd (maMul (maMonomial expInt2 (0, 0) 1) (maZero expInt2))
          (maNeg (maMul (maMonomial expInt2 (0, 1) 1) (maMonomial expInt2 (-1, -1) (-1)))))) = maZero expInt2
      rw [hzero_mul, hzero_add, hzero_add, h1, hneg_mon, hneg_mon, hneg_mon, one_mul, neg_neg]
      exact hself_cancel (-1, 0) 1
    · change maAdd (maAdd (maMonomial expInt2 (0, -1) (-1)) (maNeg (maZero expInt2)))
        (maNeg (maAdd (maMul (maMonomial expInt2 (0, 0) 1) (maZero expInt2))
          (maMul (maMonomial expInt2 (1, 0) 1) (maMonomial expInt2 (-1, -1) (-1))))) = maZero expInt2
      rw [hzero_mul, hneg_zero, hadd_zero, hzero_add, h1, hneg_mon, one_mul, neg_neg]
      have hcomm := hself_cancel (0, -1) 1
      exact (maExt fun e => by rw [maCoeff_add, add_comm, ← maCoeff_add]; rfl).trans hcomm
  · refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · change maAdd (maAdd (maZero expInt2) (maNeg (maZero expInt2)))
        (maNeg (maAdd (maAdd (maMonomial expInt2 (-1, -1) (-1)) (maNeg (maZero expInt2))) (maNeg (maZero expInt2)))) =
        maMul (maMonomial expInt2 (0, 0) 1) (maMonomial expInt2 (-1, -1) 1)
      rw [hneg_zero, hadd_zero, hadd_zero, hadd_zero, hzero_add, hneg_mon, neg_neg, h1, one_mul]
      rfl
    · change maAdd (maAdd (maZero expInt2) (maNeg (maZero expInt2)))
        (maNeg (maAdd (maAdd (maZero expInt2) (maNeg (maMonomial expInt2 (0, -1) (-1)))) (maNeg (maZero expInt2)))) =
        maMul (maMonomial expInt2 (1, 0) (-1)) (maMonomial expInt2 (-1, -1) 1)
      rw [hneg_zero, hadd_zero, hadd_zero, hzero_add, hzero_add, hneg_mon, hneg_mon, neg_neg, h1, mul_one]
      rfl
    · change maAdd (maAdd (maZero expInt2) (maNeg (maMonomial expInt2 (-1, 0) (-1))))
        (maNeg (maAdd (maAdd (maZero expInt2) (maNeg (maZero expInt2))) (maNeg (maZero expInt2)))) =
        maMul (maMonomial expInt2 (0, 1) 1) (maMonomial expInt2 (-1, -1) 1)
      rw [hneg_zero, hadd_zero, hadd_zero, hzero_add, hneg_zero, hadd_zero, hneg_mon, neg_neg, h1, one_mul]
      rfl

/-- Proof of (3b): 3-open cover obstruction to gluing morphisms on `ℙ²_k`. -/
private theorem proof_3b (k : Type) [Field k] :
    ∃ (X : RingedCover3 k) (E F : Cover3Complex X)
      (φ0 : ChainMap E.U0 F.U0) (φ1 : ChainMap E.U1 F.U1) (φ2 : ChainMap E.U2 F.U2)
      (φ01 : ChainMap E.U01 F.U01) (φ02 : ChainMap E.U02 F.U02) (φ12 : ChainMap E.U12 F.U12),
      E.IsBoundedLocallyFree ∧ F.IsBoundedLocallyFree ∧
      Nonempty (SemiChainHomotopy (compSemiRight F.r0_01 φ0) (compSemiLeft φ01 E.r0_01)) ∧
      Nonempty (SemiChainHomotopy (compSemiRight F.r1_01 φ1) (compSemiLeft φ01 E.r1_01)) ∧
      Nonempty (SemiChainHomotopy (compSemiRight F.r0_02 φ0) (compSemiLeft φ02 E.r0_02)) ∧
      Nonempty (SemiChainHomotopy (compSemiRight F.r2_02 φ2) (compSemiLeft φ02 E.r2_02)) ∧
      Nonempty (SemiChainHomotopy (compSemiRight F.r1_12 φ1) (compSemiLeft φ12 E.r1_12)) ∧
      Nonempty (SemiChainHomotopy (compSemiRight F.r2_12 φ2) (compSemiLeft φ12 E.r2_12)) ∧
      ¬ ∃ Φ : DerivedMor3 E F, Φ.RestrictsTo φ0 φ1 φ2 := by
  have h0_01 : SemiChainHomotopy (compSemiRight (p2F k).r0_01 (p2Phi0 k)) (compSemiLeft (p2Phi01 k) (p2E k).r0_01) :=
    semiHomRefl fun n _ => by
      by_cases h1 : n = -1
      · subst h1; rfl
      · exact shift1Complex_subsingleton h1 _ _
  have h0_02 : SemiChainHomotopy (compSemiRight (p2F k).r0_02 (p2Phi0 k)) (compSemiLeft (p2Phi02 k) (p2E k).r0_02) :=
    semiHomRefl fun n _ => by
      by_cases h1 : n = -1
      · subst h1; rfl
      · exact shift1Complex_subsingleton h1 _ _
  have h1_12 : SemiChainHomotopy (compSemiRight (p2F k).r1_12 (p2Phi1 k)) (compSemiLeft (p2Phi12 k) (p2E k).r1_12) :=
    semiHomRefl fun n _ => by
      by_cases h1 : n = -1
      · subst h1; rfl
      · exact shift1Complex_subsingleton h1 _ _
  have h1_01 : SemiChainHomotopy (compSemiRight (p2F k).r1_01 (p2Phi1 k)) (compSemiLeft (p2Phi01 k) (p2E k).r1_01) := by
    let s : RLin (p2O_U01 k) (p2O_U01 k) :=
      subMonoidShift expInt2 p2P01_zero p2P01_add p2P01_add p2P01_add (-1, 0) (-1 : k)
        (fun ⟨_, b⟩ h => by change decide (0 ≤ b + -0) = false; simp only [p2P01, decide_eq_false_iff_not] at h ⊢; omega)
    let H : SemiLin (P2Cover k).res1_01 (prod3Mod (p2O_U1 k (-1)) (p2O_U1 k (-1)) (p2O_U1 k (-1))) (p2O_U01 k) :=
      { toFun := fun x => s.toFun ⟨x.2.2.1, fun ⟨a, b⟩ h => x.2.2.2 (a, b) (by simp only [p2O1Pred, p2P01, decide_eq_false_iff_not] at h ⊢; omega)⟩
        map_add := fun x y => s.map_add ⟨x.2.2.1, _⟩ ⟨y.2.2.1, _⟩
        map_smul := fun r x => s.map_smul ((P2Cover k).res1_01.toFun r) ⟨x.2.2.1, _⟩ }
    exact mkShift1SemiHom H fun ⟨x, y, _⟩ => Subtype.ext (maExt fun ⟨a, b⟩ => by
      change maCoeff (maAdd (maMul (maMonomial expInt2 (-1, 0) (-1)) y.1) (maNeg x.1)) (a, b) =
        maCoeff (maMul (maMonomial expInt2 (-1, 0) (-1))
          (maAdd (maMul (maMonomial expInt2 (0, 0) 1) y.1) (maMul (maMonomial expInt2 (1, 0) 1) x.1))) (a, b)
      rw [maCoeff_add, maCoeff_neg, maCoeff_mul_monomial, maCoeff_mul_monomial, maCoeff_add,
        maCoeff_mul_monomial, maCoeff_mul_monomial, mul_add]
      have h1 : expInt2.esub (expInt2.esub (a, b) (-1, 0)) (0, 0) = expInt2.esub (a, b) (-1, 0) :=
        Prod.ext (by change (a + -(-1)) + -0 = a + -(-1); omega) (by change (b + -0) + -0 = b + -0; omega)
      have h2 : expInt2.esub (expInt2.esub (a, b) (-1, 0)) (1, 0) = (a, b) :=
        Prod.ext (by change (a + -(-1)) + -1 = a; omega) (by change (b + -0) + -0 = b; omega)
      rw [h1, h2, one_mul, one_mul, neg_one_mul, neg_one_mul])
  have h2_02 : SemiChainHomotopy (compSemiRight (p2F k).r2_02 (p2Phi2 k)) (compSemiLeft (p2Phi02 k) (p2E k).r2_02) := by
    let s : RLin (p2O_U02 k) (p2O_U02 k) :=
      subMonoidShift expInt2 p2P02_zero p2P02_add p2P02_add p2P02_add (0, -1) (1 : k)
        (fun ⟨a, _⟩ h => by change decide (0 ≤ a + -0) = false; simp only [p2P02, decide_eq_false_iff_not] at h ⊢; omega)
    let H : SemiLin (P2Cover k).res2_02 (prod3Mod (p2O_U2 k (-1)) (p2O_U2 k (-1)) (p2O_U2 k (-1))) (p2O_U02 k) :=
      { toFun := fun x => s.toFun ⟨x.2.1.1, fun ⟨a, b⟩ h => x.2.1.2 (a, b) (by simp only [p2O2Pred, p2P02, decide_eq_false_iff_not] at h ⊢; omega)⟩
        map_add := fun x y => s.map_add ⟨x.2.1.1, _⟩ ⟨y.2.1.1, _⟩
        map_smul := fun r x => s.map_smul ((P2Cover k).res2_02.toFun r) ⟨x.2.1.1, _⟩ }
    exact mkShift1SemiHom H fun ⟨x, _, z⟩ => Subtype.ext (maExt fun ⟨a, b⟩ => by
      change maCoeff (maAdd (maMul (maMonomial expInt2 (0, -1) 1) z.1) (maNeg x.1)) (a, b) =
        maCoeff (maMul (maMonomial expInt2 (0, -1) 1)
          (maAdd (maMul (maMonomial expInt2 (0, 0) 1) z.1) (maNeg (maMul (maMonomial expInt2 (0, 1) 1) x.1)))) (a, b)
      rw [maCoeff_add, maCoeff_neg, maCoeff_mul_monomial, maCoeff_mul_monomial, maCoeff_add, maCoeff_neg,
        maCoeff_mul_monomial, maCoeff_mul_monomial, one_mul, one_mul, one_mul, one_mul]
      have h1 : expInt2.esub (expInt2.esub (a, b) (0, -1)) (0, 0) = expInt2.esub (a, b) (0, -1) :=
        Prod.ext (by change (a + -0) + -0 = a + -0; omega) (by change (b + -(-1)) + -0 = b + -(-1); omega)
      have h2 : expInt2.esub (expInt2.esub (a, b) (0, -1)) (0, 1) = (a, b) :=
        Prod.ext (by change (a + -0) + -0 = a; omega) (by change (b + -(-1)) + -1 = b; omega)
      rw [h1, h2])
  have h2_12 : SemiChainHomotopy (compSemiRight (p2F k).r2_12 (p2Phi2 k)) (compSemiLeft (p2Phi12 k) (p2E k).r2_12) := by
    let s : RLin (p2O_U12 k (-1)) (p2O_U12 k (-3)) :=
      subMonoidShift expInt2 p2P12_zero p2P12_add (p2O12_mul (-1)) (p2O12_mul (-3)) (-1, -1) (-1 : k)
        (fun ⟨a, b⟩ h => by change decide ((a + -(-1)) + (b + -(-1)) ≤ -1) = false; simp only [p2O12Pred, decide_eq_false_iff_not] at h ⊢; omega)
    let H : SemiLin (P2Cover k).res2_12 (prod3Mod (p2O_U2 k (-1)) (p2O_U2 k (-1)) (p2O_U2 k (-1))) (p2O_U12 k (-3)) :=
      { toFun := fun x => s.toFun ⟨x.1.1, fun ⟨a, b⟩ h => x.1.2 (a, b) (by simp only [p2O2Pred, p2O12Pred, decide_eq_false_iff_not] at h ⊢; omega)⟩
        map_add := fun x y => s.map_add ⟨x.1.1, _⟩ ⟨y.1.1, _⟩
        map_smul := fun r x => s.map_smul ((P2Cover k).res2_12.toFun r) ⟨x.1.1, _⟩ }
    exact mkShift1SemiHom H fun ⟨_, y, z⟩ => Subtype.ext (maExt fun ⟨a, b⟩ => by
      change maCoeff (maAdd (maMul (maMonomial expInt2 (0, -1) 1) z.1)
          (maNeg (maMul (maMonomial expInt2 (-1, 0) (-1)) y.1))) (a, b) =
        maCoeff (maMul (maMonomial expInt2 (-1, -1) (-1))
          (maNeg (maAdd (maMul (maMonomial expInt2 (1, 0) 1) z.1) (maMul (maMonomial expInt2 (0, 1) 1) y.1)))) (a, b)
      rw [maCoeff_add, maCoeff_neg, maCoeff_mul_monomial, maCoeff_mul_monomial,
        maCoeff_mul_monomial, maCoeff_neg, maCoeff_add, maCoeff_mul_monomial, maCoeff_mul_monomial]
      have h1 : expInt2.esub (expInt2.esub (a, b) (-1, -1)) (1, 0) = expInt2.esub (a, b) (0, -1) :=
        Prod.ext (by change (a + -(-1)) + -1 = a + -0; omega) (by change (b + -(-1)) + -0 = b + -(-1); omega)
      have h2 : expInt2.esub (expInt2.esub (a, b) (-1, -1)) (0, 1) = expInt2.esub (a, b) (-1, 0) :=
        Prod.ext (by change (a + -(-1)) + -0 = a + -(-1); omega) (by change (b + -(-1)) + -1 = b + -0; omega)
      rw [h1, h2, one_mul, one_mul, neg_one_mul, neg_one_mul, neg_neg, neg_neg])
  refine ⟨P2Cover k, p2E k, p2F k, p2Phi0 k, p2Phi1 k, p2Phi2 k, p2Phi01 k, p2Phi02 k, p2Phi12 k,
    p2E_isBLF k, p2F_isBLF k, ⟨h0_01⟩, ⟨h1_01⟩, ⟨h0_02⟩, ⟨h2_02⟩, ⟨h1_12⟩, ⟨h2_12⟩, ?_⟩
  rintro ⟨Φ, hR0, _, _⟩
  let Ψ : DerivedMor3 (p2F k) (p2F k) := DerivedMor3.comp Φ (DerivedMor3.ofMor (p2Iota k))
  let one0 : ((p2F k).U0.obj (-2 + 1)).Carrier := ⟨maMonomial expInt2 (0, 0) 1, fun e h => by
    rw [maCoeff_monomial]
    cases expInt2.dec (0, 0) e with
    | isTrue ht => subst ht; exact Bool.noConfusion h
    | isFalse _ => rfl⟩
  have h1_cyc : IsCocycle (p2E k).U0 (-2 + 1) (((p2Iota k).m0.f (-2 + 1)).toFun one0) := by
    change ((p2E k).U0.d (-2 + 1)).toFun (((p2Iota k).m0.f (-2 + 1)).toFun one0) = _
    rw [(p2Iota k).m0.comm (-2 + 1) one0]
    exact rlin_map_zero _
  have hPhi_one : Φ.MapsCohom0 (-2) (((p2Iota k).m0.f (-2 + 1)).toFun one0) one0 := by
    have h0 := hR0 (-2) (((p2Iota k).m0.f (-2 + 1)).toFun one0) h1_cyc
    have heq : ((p2Phi0 k).f (-2 + 1)).toFun (((p2Iota k).m0.f (-2 + 1)).toFun one0) = one0 :=
      Subtype.ext (maMul_one_monomial expInt2 one0.1)
    rw [heq] at h0
    exact h0
  have hPsi0 : Ψ.MapsCohom0 (-2) one0 one0 :=
    ⟨((p2Iota k).m0.f (-2 + 1)).toFun one0, h1_cyc,
      ⟨((p2E k).U0.obj (-2)).zero, by rw [rlin_map_zero, rm_sub_self]⟩, hPhi_one⟩
  have hPsi012_one := derivedMor3_mapsCohom0_to_012 Ψ (-2) one0 one0 hPsi0
  have hPsi012_uv := derivedMor3_mapsCohom012_smul Ψ (-2) (p2UVInv k) _ _ hPsi012_one
  have hsmul_one : ((p2F k).U012.obj (-2 + 1)).smul (p2UVInv k)
      (((p2F k).r01_012.f (-2 + 1)).toFun (((p2F k).r0_01.f (-2 + 1)).toFun one0)) = p2UVInv k := by
    apply Subtype.ext; apply maExt; intro ⟨a, b⟩
    change maCoeff (maMul (maMonomial expInt2 (-1, -1) 1) (maMonomial expInt2 (0, 0) 1)) (a, b) =
      maCoeff (maMonomial expInt2 (-1, -1) 1) (a, b)
    rw [maCoeff_mul_monomial, one_mul, maCoeff_monomial, maCoeff_monomial]
    have hiff : (0, 0) = expInt2.esub (a, b) (-1, -1) ↔ (-1, -1) = (a, b) := by
      constructor
      · intro h
        have ha := congrArg Prod.fst h; have hb := congrArg Prod.snd h
        change (0 : Int) = a + -(-1) at ha; change (0 : Int) = b + -(-1) at hb
        exact Prod.ext (by omega) (by omega)
      · intro h
        have ha := congrArg Prod.fst h; have hb := congrArg Prod.snd h
        dsimp only at ha hb; subst ha; subst hb; rfl
    cases expInt2.dec (0, 0) (expInt2.esub (a, b) (-1, -1)) with
    | isTrue ht =>
      cases expInt2.dec (-1, -1) (a, b) with
      | isTrue _ => rfl
      | isFalse hf => exact absurd (hiff.mp ht) hf
    | isFalse hf =>
      cases expInt2.dec (-1, -1) (a, b) with
      | isTrue ht => exact absurd (hiff.mpr ht) hf
      | isFalse _ => rfl
  rw [hsmul_one] at hPsi012_uv
  let uv012 : ((p2F k).U012.obj (-2 + 1)).Carrier := p2UVInv k
  have hPsi_cech := derivedMor3_mapsCohom012_to_cech3 Ψ (-2) uv012 uv012 hPsi012_uv
  rcases hPsi_cech with ⟨z, hz_cyc, hIota_z, hPhi_z⟩
  have hIota_cob : AbCoboundary (cech3 (p2E k)) (-2 + 2)
      (((cech3Mor (p2Iota k)).f (-2 + 2 + 1)).toFun
        ((by omega : -2 + 1 + 2 = -2 + 2 + 1) ▸ cech3Incl (p2F k) (-2 + 1) uv012)) := by
    refine ⟨p2WitnessW k, ?_⟩
    have h0 : ((cech3 (p2E k)).d 0).toFun (p2WitnessW k) =
        ((by omega : -2 + 1 + 2 = -2 + 2 + 1) ▸
          cech3Incl (p2E k) (-2 + 1) (((p2Iota k).m012.f (-2 + 1)).toFun uv012)) :=
      p2WitnessW_diff k
    change ((cech3 (p2E k)).d 0).toFun (p2WitnessW k) = _
    rw [h0, ← cech3Mor_incl (p2Iota k) (-2 + 1) uv012,
      ab_cast_map (cech3Mor (p2Iota k)) (by omega : -2 + 1 + 2 = -2 + 2 + 1)]
  have hz_cob : AbCoboundary (cech3 (p2E k)) (-2 + 2) z := by
    rcases hIota_cob with ⟨w1, hw1⟩
    rcases hIota_z with ⟨w2, hw2⟩
    refine ⟨((cech3 (p2E k)).obj (-2 + 2)).sub w1 w2, ?_⟩
    rw [abhom_map_sub, hw1, hw2]
    change ((cech3 (p2E k)).obj (-2 + 2 + 1)).add _
      (((cech3 (p2E k)).obj (-2 + 2 + 1)).neg (((cech3 (p2E k)).obj (-2 + 2 + 1)).sub _ z)) = z
    rw [ab_neg_sub, ((cech3 (p2E k)).obj (-2 + 2 + 1)).add_comm, ab_add_sub_cancel]
  have huv_cyc : AbCocycle (cech3 (p2F k)) (-2 + 2 + 1)
      ((by omega : -2 + 1 + 2 = -2 + 2 + 1) ▸ cech3Incl (p2F k) (-2 + 1) uv012) := by
    change ((cech3 (p2F k)).d (-2 + 2 + 1)).toFun _ = _
    rw [← ab_cast_d (cech3 (p2F k)) (by omega : -2 + 1 + 2 = -2 + 2 + 1) (by omega),
      cech3Diff_incl]
    have hd0 : ((p2F k).U012.d (-2 + 1)).toFun uv012 = ((p2F k).U012.obj (-2 + 1 + 1)).zero :=
      shift1Complex_subsingleton (by omega) _ _
    rw [hd0, cech3Incl_zero]
    have htr : ∀ {u v w : Int} (h1 : u = v) (h2 : v = w),
        (h2 ▸ h1 ▸ ((cech3 (p2F k)).obj u).zero : ((cech3 (p2F k)).obj w).Carrier) =
          ((cech3 (p2F k)).obj w).zero := by intro u v w h1 h2; subst h1; subst h2; rfl
    exact @htr (-2 + 1 + 1 + 2) (-2 + 1 + 2 + 1) (-2 + 2 + 1 + 1) (by omega) (by omega)
  have huv_cob := derivedMor3_mapsCech3_coboundary Φ (-2 + 2) z _ huv_cyc hPhi_z hz_cob
  rcases huv_cob with ⟨⟨⟨_a0, _a1, b01⟩, _a2, ⟨b02, b12, _c⟩⟩, hcob⟩
  have hslot := congrArg (fun t => t.2.2.2.2) hcob
  have hcoeff := congrArg (fun x : (p2O_U012 k).Carrier => maCoeff x.1 (-1, -1)) hslot
  have hb01 : maCoeff b01.1 (-1, -1) = 0 := b01.2 (-1, -1) (by decide)
  have hb02 : maCoeff b02.1 (-1, -1) = 0 := b02.2 (-1, -1) (by decide)
  have hb12 : maCoeff b12.1 (-1, -1) = 0 := b12.2 (-1, -1) (by decide)
  change maCoeff (maAdd (maAdd (maZero expInt2) (maNeg b01.1))
    (maNeg (maAdd (maAdd b12.1 (maNeg b02.1)) (maNeg (maZero expInt2))))) (-1, -1) =
    maCoeff (maMonomial expInt2 (-1, -1) 1) (-1, -1) at hcoeff
  rw [maCoeff_add, maCoeff_add, maCoeff_zero, maCoeff_neg, maCoeff_neg, maCoeff_add,
    maCoeff_add, maCoeff_neg, maCoeff_neg, maCoeff_zero, hb01, hb02, hb12, maCoeff_monomial] at hcoeff
  change 0 + -0 + -(0 + -0 + -0) = 1 at hcoeff
  simp only [neg_zero, add_zero] at hcoeff
  exact k_zero_ne_one hcoeff

end MO330115Proof

theorem OMA.solution : type_of% @OMA.S_mo_330115.main :=
  ⟨@MO330115Proof.proof_1a, @MO330115Proof.proof_1b, @MO330115Proof.proof_2a,
   @MO330115Proof.proof_2b, @MO330115Proof.proof_3a, @MO330115Proof.proof_3b⟩
