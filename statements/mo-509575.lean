import Mathlib

/-!
# Does break of Extensionality affect synonymy between these cardinality based arithmetic theories?

Source: https://mathoverflow.net/questions/509575
Credit: @bufoproover

Work in strict two-sorted first-order logic. Lowercase variables range over
numbers and uppercase variables over sets of numbers; both sorts are nonempty
and disjoint. Equality is allowed across sorts. Membership goes from numbers to
sets, and the total cardinality function goes from sets to numbers. These are
sorts of an arbitrary model, not fixed to the standard naturals and their finite
subsets.

Write Y ⊂ X when every member of Y belongs to X and some member of X does not
belong to Y. Define a < b by the existence of X and Y with Y ⊂ X, a = |Y|,
and b = |X|. Read y > n as n < y, and y ≤ z as y < z or y = z.

The axioms are:
* Numbers: every number is the cardinality of some set.
* Comprehension: for every first-order formula φ and every number n, there is a
  set X such that, for every number y, y ∈ X iff ¬(n < y) and φ holds at y.
  The output variable X is not free in φ. The bound n may occur in φ, and any
  other free parameters of either sort are universally closed.
* Irreflexive: no number is strictly less than itself.
* Actuation: for every set X and every number a < |X|, there is a proper
  subset Y of X with a = |Y|.
* Order: every set with a member has a member y such that y ≤ z for every
  member z of that set.

Is this theory synonymous with the prior posted theory at
https://mathoverflow.net/questions/484444? The prior theory requires a unique
X in every comprehension instance and states the Order antecedent as X ≠ ∅,
where ∅ is the unique set with no members. The answer asserted here is no.

The encoding uses a single carrier partitioned by the number predicate and its
complement, with quantifiers restricted to the indicated sorts. The cardinality
symbol is represented by its total, single-valued graph on the set sort.
Comprehension is a schema over first-order formulas in this presentation.
Its free-variable indices consist of a block `Fin k` for the additional
parameters, followed by two singleton slots for n and y, respectively;
there is no slot for X. Parameters range over the whole carrier to cover all
assignments of sorts, which can equivalently be handled by splitting into
the two sorts.

Synonymy means definitional equivalence: each theory is interpreted in the
other by parameter-free definitions on the same carrier with unchanged
equality, and each composite is the identity interpretation modulo its source
theory. These conditions are stated in every model, so the composites must
recover the original relations on the nose, not merely up to isomorphism.
-/

namespace OMA.S_mo_509575

open FirstOrder.Language

abbrev Lang : FirstOrder.Language where
  Functions := fun _ => Empty
  Relations := fun
    | 1 => Unit
    | 2 => Bool
    | _ => Empty

abbrev Form (α : Type) := Lang.Formula α

abbrev Binder (α : Type) :=
  (α → α ⊕ Unit) → (α ⊕ Unit) → Form (α ⊕ Unit)

def atomF {α : Type} {n : ℕ} (r : Lang.Relations n) (v : Fin n → α) : Form α :=
  BoundedFormula.rel r (fun i => Term.var (Sum.inl (v i)))

def numF {α : Type} (x : α) : Form α :=
  atomF (n := 1) () ![x]

def memF {α : Type} (x X : α) : Form α :=
  atomF (n := 2) false ![x, X]

def cardF {α : Type} (X a : α) : Form α :=
  atomF (n := 2) true ![X, a]

def eqF {α : Type} (x y : α) : Form α :=
  BoundedFormula.equal (Term.var (Sum.inl x)) (Term.var (Sum.inl y))

noncomputable def allF {α : Type} (p : Binder α) : Form α :=
  Formula.iAlls Unit (p Sum.inl (Sum.inr ()))

noncomputable def exF {α : Type} (p : Binder α) : Form α :=
  (allF fun e x => (p e x).not).not

def sortF {α : Type} (isNumber : Bool) (x : α) : Form α :=
  if isNumber then numF x else (numF x).not

noncomputable def allSort {α : Type} (isNumber : Bool) (p : Binder α) : Form α :=
  allF fun e x => (sortF isNumber x).imp (p e x)

noncomputable def exSort {α : Type} (isNumber : Bool) (p : Binder α) : Form α :=
  exF fun e x => sortF isNumber x ⊓ p e x

noncomputable def properF {α : Type} (Y X : α) : Form α :=
  (allSort true fun e y => (memF y (e Y)).imp (memF y (e X))) ⊓
  (exSort true fun e x => memF x (e X) ⊓ (memF x (e Y)).not)

noncomputable def ltF {α : Type} (a b : α) : Form α :=
  exSort false fun e X =>
    exSort false fun f Y =>
      properF Y (f X) ⊓ cardF Y (f (e a)) ⊓ cardF (f X) (f (e b))

noncomputable def sortsAxiom : Lang.Sentence :=
  (exF fun _ x => numF x) ⊓ (exF fun _ X => (numF X).not)

noncomputable def typingAxiom : Lang.Sentence :=
  allF fun e x =>
    allF fun f y =>
      ((memF (f x) y).imp (numF (f x) ⊓ (numF y).not)) ⊓
      ((cardF (f x) y).imp ((numF (f x)).not ⊓ numF y))

noncomputable def cardinalityAxiom : Lang.Sentence :=
  allSort false fun _ X =>
    exSort true fun e a =>
      cardF (e X) a ⊓
        (allSort true fun f b =>
          (cardF (f (e X)) b).imp (eqF b (f a)))

noncomputable def numbersAxiom : Lang.Sentence :=
  allSort true fun _ a =>
    exSort false fun e X => cardF X (e a)

noncomputable def irreflexiveAxiom : Lang.Sentence :=
  allSort true fun _ n => (ltF n n).not

noncomputable def actuationAxiom : Lang.Sentence :=
  allSort false fun _ X =>
    allSort true fun e a =>
      (exSort true fun f b => cardF (f (e X)) b ⊓ ltF (f a) b).imp
        (exSort false fun f Y => properF Y (f (e X)) ⊓ cardF Y (f a))

noncomputable def orderAxiom (unique : Bool) : Lang.Sentence :=
  allSort false fun _ X =>
    let premise :=
      if unique then
        exSort false fun e E =>
          (allSort true fun f x => (memF x (f E)).not) ⊓ (eqF (e X) E).not
      else
        exSort true fun e x => memF x (e X)
    premise.imp
      (exSort true fun e y =>
        memF y (e X) ⊓
          (allSort true fun f z =>
            (memF z (f (e X))).imp (ltF (f y) z ⊔ eqF (f y) z)))

abbrev CompVars (k : ℕ) := Fin k ⊕ (Unit ⊕ Unit)

noncomputable def compBody {α : Type} {k : ℕ}
    (φ : Form (CompVars k)) (p : Fin k → α) (n X : α) : Form α :=
  allSort true fun e y =>
    let lhs := memF y (e X)
    let rhs := (ltF (e n) y).not ⊓
      Formula.relabel
        (Sum.elim (fun i => e (p i)) (Sum.elim (fun _ => e n) (fun _ => y))) φ
    (lhs.imp rhs) ⊓ (rhs.imp lhs)

noncomputable def compAxiom (unique : Bool) {k : ℕ}
    (φ : Form (CompVars k)) : Lang.Sentence :=
  Formula.iAlls (Fin k)
    (allSort true fun e n =>
      exSort false fun f X =>
        let p := fun i : Fin k => f (e (Sum.inr i))
        let body := compBody φ p (f n) X
        if unique then
          body ⊓
            (allSort false fun g Y =>
              (compBody φ (fun i => g (p i)) (g (f n)) Y).imp (eqF Y (g X)))
        else
          body)

noncomputable def cardinalityTheory (unique : Bool) : Lang.Theory :=
  {sortsAxiom, typingAxiom, cardinalityAxiom, numbersAxiom, irreflexiveAxiom,
    actuationAxiom, orderAxiom unique} ∪
  {σ | ∃ (k : ℕ) (φ : Form (CompVars k)), σ = compAxiom unique φ}

abbrev Interpretation := (n : ℕ) → Lang.Relations n → Form (Fin n)

def interpret (I : Interpretation) {M : Type*} (S : Lang.Structure M) :
    Lang.Structure M :=
  letI : Lang.Structure M := S
  { funMap := fun {_n} f _ => Empty.elim f
    RelMap := fun {n} r v => Formula.Realize (I n r) v }

def models (T : Lang.Theory) {M : Type*} (S : Lang.Structure M) : Prop :=
  letI : Lang.Structure M := S
  T.Model M

def Synonymous (T U : Lang.Theory) : Prop :=
  ∃ I J : Interpretation,
    ∀ (M : Type*) (S : Lang.Structure M),
      (models T S → models U (interpret I S) ∧ interpret J (interpret I S) = S) ∧
      (models U S → models T (interpret J S) ∧ interpret I (interpret J S) = S)

theorem main : ¬ Synonymous (cardinalityTheory false) (cardinalityTheory true) := by
  sorry

end OMA.S_mo_509575
