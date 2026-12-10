import Mathlib

/-!
# Does every Tarski plane embed into a 3-dimensional Tarski space?

Source: https://mathoverflow.net/questions/438323
Credit: @nlhoahiep

Question, as the source states it: "Does every Tarski plane embed into a 3-dimensional
Tarski space?"

Conventions (following Schwabhäuser, Szmielew, and Tarski, *Metamathematische Methoden in der
Geometrie*, 1983, as cited in the source):
* A Tarski space (`TarskiSpace`) is a relational structure `(Carrier, B, Cong)` consisting of a
  type `Carrier : Type u`, a ternary betweenness relation `B`, and a quaternary congruence
  relation `Cong` satisfying the seven Tarski axioms A1–A7 (omitting Euclid's axiom, continuity,
  and the dimension axioms): (1) reflexivity of congruence (`Cong a b b a`), (2) identity of
  congruence (`Cong a b c c → a = b`), (3) transitivity of congruence
  (`Cong a b p q → Cong a b r s → Cong p q r s`), (4) identity of betweenness
  (`B a b a → a = b`), (5) outer five-segment axiom, (6) segment construction, and (7) inner
  Pasch axiom.
* Three points `a, b, c` are collinear (`TarskiSpace.Col`) iff `B a b c ∨ B b c a ∨ B c a b`.
* A Tarski plane (`IsTarskiPlane`) is a 2-dimensional Tarski space, i.e., a Tarski space
  satisfying the lower and upper 2-dimensional axioms (`A8⁽²⁾` and `A9⁽²⁾`): there exist three
  non-collinear points, and any three points equidistant from two distinct points are collinear.
* A 3-dimensional Tarski space (`IsTarskiSpace3D`) is a Tarski space satisfying the lower and
  upper 3-dimensional axioms (`A8⁽³⁾` and `A9⁽³⁾`): there exist two distinct points and three
  non-collinear points equidistant from them (the negation of `A9⁽²⁾`), and any three points
  equidistant from three pairwise distinct points are collinear (which over A1–A7 is equivalent
  to requiring the three base points to be non-collinear).
* An embedding (`Embedding X Y`) of Tarski spaces is a model-theoretic embedding of relational
  structures: an injective map `toFun : X.Carrier → Y.Carrier` preserving and reflecting both
  `B` and `Cong`.
* `X` and `Y` live in an arbitrary universe `Type u`. Since the theory of 3-dimensional Tarski
  spaces is first-order in a finite signature, by downward Löwenheim–Skolem any 3-dimensional
  Tarski space containing `X` has an elementary substructure of the same cardinality as `X`
  containing `X`, so quantifying `Y` in `Type u` loses no generality.

`main` states the positive answer.
-/

namespace OMA.S_mo_438323

universe u

/-- A Tarski space: a set equipped with ternary betweenness `B` and quaternary congruence `Cong`
satisfying the seven dimension-free, continuity-free, parallel-free Tarski axioms (A1–A7 in
Schwabhäuser, Szmielew, and Tarski). -/
structure TarskiSpace : Type (u + 1) where
  /-- The underlying set of points. -/
  Carrier : Type u
  /-- Betweenness relation: `B a b c` means `b` lies (non-strictly) between `a` and `c`. -/
  B : Carrier → Carrier → Carrier → Prop
  /-- Segment congruence relation: `Cong a b c d` means `ab ≡ cd`. -/
  Cong : Carrier → Carrier → Carrier → Carrier → Prop
  /-- (1) Reflexivity of congruence (A1). -/
  cong_refl : ∀ a b : Carrier, Cong a b b a
  /-- (2) Identity of congruence (A3). -/
  cong_identity : ∀ a b c : Carrier, Cong a b c c → a = b
  /-- (3) Transitivity of congruence (A2). -/
  cong_trans : ∀ a b p q r s : Carrier, Cong a b p q → Cong a b r s → Cong p q r s
  /-- (4) Identity of betweenness (A6). -/
  bet_identity : ∀ a b : Carrier, B a b a → a = b
  /-- (5) Outer five-segment axiom (A5). -/
  five_segment : ∀ a b c d a' b' c' d' : Carrier,
    a ≠ b → B a b c → B a' b' c' →
    Cong a b a' b' → Cong b c b' c' → Cong a d a' d' → Cong b d b' d' →
    Cong c d c' d'
  /-- (6) Segment construction axiom (A4). -/
  segment_construction : ∀ a b c d : Carrier, ∃ x : Carrier, B a b x ∧ Cong b x c d
  /-- (7) Inner Pasch axiom (A7). -/
  inner_pasch : ∀ a b c p q : Carrier, B a p c → B b q c → ∃ x : Carrier, B p x b ∧ B q x a

/-- Collinearity of three points in a Tarski space. -/
def TarskiSpace.Col (X : TarskiSpace.{u}) (a b c : X.Carrier) : Prop :=
  X.B a b c ∨ X.B b c a ∨ X.B c a b

/-- A Tarski plane (2-dimensional Tarski space): satisfies the lower and upper 2-dimensional
axioms `A8⁽²⁾` and `A9⁽²⁾`. -/
def IsTarskiPlane (X : TarskiSpace.{u}) : Prop :=
  (∃ a b c : X.Carrier, ¬ X.Col a b c) ∧
  (∀ a b c p q : X.Carrier,
    p ≠ q → X.Cong a p a q → X.Cong b p b q → X.Cong c p c q → X.Col a b c)

/-- A 3-dimensional Tarski space: satisfies the lower and upper 3-dimensional axioms
`A8⁽³⁾` and `A9⁽³⁾`. -/
def IsTarskiSpace3D (X : TarskiSpace.{u}) : Prop :=
  (∃ a b c p q : X.Carrier,
    p ≠ q ∧ X.Cong a p a q ∧ X.Cong b p b q ∧ X.Cong c p c q ∧ ¬ X.Col a b c) ∧
  (∀ a b c p q r : X.Carrier,
    p ≠ q → q ≠ r → p ≠ r →
    X.Cong a p a q → X.Cong a q a r →
    X.Cong b p b q → X.Cong b q b r →
    X.Cong c p c q → X.Cong c q c r →
    X.Col a b c)

/-- An embedding of Tarski spaces: an injective map preserving and reflecting betweenness
and congruence. -/
structure Embedding (X Y : TarskiSpace.{u}) : Type u where
  /-- The underlying map of points. -/
  toFun : X.Carrier → Y.Carrier
  /-- Injectivity of the underlying map. -/
  injective : Function.Injective toFun
  /-- Preservation and reflection of betweenness. -/
  map_bet : ∀ a b c : X.Carrier, X.B a b c ↔ Y.B (toFun a) (toFun b) (toFun c)
  /-- Preservation and reflection of congruence. -/
  map_cong : ∀ a b c d : X.Carrier,
    X.Cong a b c d ↔ Y.Cong (toFun a) (toFun b) (toFun c) (toFun d)

theorem main :
    ∀ X : TarskiSpace.{u}, IsTarskiPlane X →
      ∃ Y : TarskiSpace.{u}, IsTarskiSpace3D Y ∧ Nonempty (Embedding X Y) := by
  sorry

end OMA.S_mo_438323
