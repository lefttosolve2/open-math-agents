import Mathlib

/-!
# A closed formula outside the proposed class, even in a Cantor space

Source https://mathoverflow.net/questions/356409, Question 2, by James E Hanson
Credit @0u-Y

The two variants of Question 2 ask for a finite disjunction of conjunctions
of a sentence and a generalized positive formula. We refute both by the same
formula with two free variables. Emil Jeřábek suggested considering guards
in two variables in the comments on the question.

The predicate GP uses ordinary Mathlib first-order syntax. Free variables
are named by V. Binding one new variable uses V ⊕ Unit, so the guard q may
be any formula on that one variable, including one that ignores it. We also
include plain universal quantification, obtainable with the true guard,
and explicit variable substitutions.

Closedness is proved for every topological structure with closed basic
relations, without requiring compactness. A single nonempty second-countable
compact Hausdorff structure separates this formula from every proposed
disjunction, even if one only asks for equivalence in that structure. In
particular the separation applies over either theory of common sentences.
This result concerns Question 2 only.
-/

namespace OMA.S_mo_356409

open FirstOrder FirstOrder.Language

inductive GP (L : Language) : {V : Type} → L.Formula V → Prop
  | yes {V} : GP L (⊤ : L.Formula V)
  | no {V} : GP L (⊥ : L.Formula V)
  | eqn {V} (s t : L.Term V) : GP L (s.equal t)
  | atom {V n} (r : L.Relations n) (t : Fin n → L.Term V) : GP L (r.formula t)
  | meet {V} {p q : L.Formula V} : GP L p → GP L q → GP L (p ⊓ q)
  | join {V} {p q : L.Formula V} : GP L p → GP L q → GP L (p ⊔ q)
  | subst {V W} {p : L.Formula V} (f : V → W) : GP L p → GP L (p.relabel f)
  | some {V} {p : L.Formula (V ⊕ Unit)} : GP L p → GP L (p.iExs Unit)
  | every {V} {p : L.Formula (V ⊕ Unit)} : GP L p → GP L (p.iAlls Unit)
  | guard {V} {p : L.Formula (V ⊕ Unit)} (q : L.Formula Unit) :
      GP L p → GP L (((q.relabel Sum.inr).imp p).iAlls Unit)

def ClosedAtoms (L : Language) (X : Type*) [TopologicalSpace X] [L.Structure X] : Prop :=
  ∀ {n} (r : L.Relations n), IsClosed {v : Fin n → X | Structure.RelMap r v}

def Separates (L : Language) (p : L.Formula Bool) (X : Type*) [L.Structure X] : Prop :=
  ∀ (k : ℕ) (s : Fin k → L.Sentence) (q : Fin k → L.Formula Bool),
    (∀ i, GP L (q i)) → ¬ ∀ v : Bool → X, p.Realize v ↔
      ∃ i, (s i).Realize (M := X) ∧ (q i).Realize v

universe u

theorem main :
    ∃ (L : FirstOrder.Language.{0,0}) (p : L.Formula Bool), L.IsRelational ∧
      (∀ (X : Type u) [TopologicalSpace X] [L.Structure X],
        ClosedAtoms L X → IsClosed {v : Bool → X | p.Realize v}) ∧
      ∃ (X : Type) (_ : TopologicalSpace X) (_ : L.Structure X),
        Nonempty X ∧ CompactSpace X ∧ T2Space X ∧ SecondCountableTopology X ∧
        ClosedAtoms L X ∧ Separates L p X := by
  sorry

end OMA.S_mo_356409
