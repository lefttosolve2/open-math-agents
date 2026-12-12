import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# Deciding whether an object is a nontrivial cartesian product

Source: https://mathoverflow.net/questions/115799
Credit: question by Jacques Carette, solution by @siddsg7. The finite-category
search in statement proposal #157931 by @marcusbuffett is a different criterion.

The question specifies a product cone and asks for sufficient conditions
for a decision procedure. The two factors must be nonterminal. The search
below needs no enumeration of the objects of the category. For the object X
it suffices to have an effective square S, a point of X, effective splittings
of idempotents on X, an enumeration of S → X, and decidable equality on
S → X and X → X. These local conditions allow infinite categories.

If X = A × B, a map m takes two inputs and combines the A coordinate
of the first with the B coordinate of the second. Freeze either input
at the chosen point to get two idempotents. The seven tests below
also work in reverse, with splittings giving both factors and both
projections. The first equivalence applies even without finiteness.
-/

namespace OMA.S_mo_115799
open CategoryTheory CategoryTheory.Limits

variable {C : Type} [Category.{0} C] {X : C}

/-- Constant arrows coming from a point of X. -/
structure Point (X : C) where
  atObj : ∀ Z : C, Z ⟶ X
  natural : ∀ {Z W : C} (u : Z ⟶ W), u ≫ atObj W = atObj Z

structure Split (e : X ⟶ X) where
  obj : C
  proj : X ⟶ obj
  inc : obj ⟶ X
  sectionEq : inc ≫ proj = 𝟙 obj
  factor : proj ≫ inc = e

abbrev Splittings (X : C) := ∀ e : X ⟶ X, e ≫ e = e → Split e

structure Candidate (X : C) where
  A : C
  B : C
  p : X ⟶ A
  q : X ⟶ B

def Proper (c : Candidate X) : Prop :=
  ¬Nonempty (IsTerminal c.A) ∧ ¬Nonempty (IsTerminal c.B) ∧
    Nonempty (IsLimit (BinaryFan.mk c.p c.q))

variable {S : BinaryFan X X} (H : IsLimit S) (b : Point X)

def left (m : S.pt ⟶ X) := BinaryFan.IsLimit.lift H (𝟙 X) (b.atObj X) ≫ m
def right (m : S.pt ⟶ X) := BinaryFan.IsLimit.lift H (b.atObj X) (𝟙 X) ≫ m

def Test (m : S.pt ⟶ X) : Prop :=
  let e := left H b m
  let f := right H b m
  e ≫ e = e ∧ f ≫ f = f ∧ e ≠ b.atObj X ≫ e ∧ f ≠ b.atObj X ≫ f ∧
  m ≫ e = S.fst ≫ e ∧ m ≫ f = S.snd ≫ f ∧ BinaryFan.IsLimit.lift H e f ≫ m = 𝟙 X

def decode (split : Splittings X) (m : S.pt ⟶ X) (h : Test H b m) : Candidate X :=
  let l := split (left H b m) h.1
  let r := split (right H b m) h.2.1
  ⟨l.obj, r.obj, l.proj, r.proj⟩

instance testDecidable [DecidableEq (X ⟶ X)] [DecidableEq (S.pt ⟶ X)]
    (m : S.pt ⟶ X) : Decidable (Test H b m) := by
  unfold Test
  dsimp only
  infer_instance

def search (split : Splittings X) [DecidableEq (X ⟶ X)] [DecidableEq (S.pt ⟶ X)] :
    List (S.pt ⟶ X) → Option (Candidate X)
  | [] => none
  | m :: ms => if h : Test H b m then some (decode H b split m h) else search split ms

def Claim : Prop :=
  ∀ {C : Type} [Category.{0} C] {X : C} {S : BinaryFan X X}
    (H : IsLimit S) (b : Point X) (split : Splittings X),
  ((∃ c : Candidate X, Proper c) ↔ ∃ m, Test H b m) ∧
  (∀ [DecidableEq (X ⟶ X)] [DecidableEq (S.pt ⟶ X)] (ms : List (S.pt ⟶ X)),
    (∀ m, m ∈ ms) →
    (∀ c, search H b split ms = some c → Proper c) ∧
    (search H b split ms = none ↔ ¬∃ c : Candidate X, Proper c))

theorem main : Claim := by
  sorry
end OMA.S_mo_115799
