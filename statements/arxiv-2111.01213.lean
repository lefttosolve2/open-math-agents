import Mathlib

/-!
# Finite Representation Property for Relation Algebra Reducts

Source: https://arxiv.org/abs/2111.01213
Credit: @bufoproover

For every reduct signature of Relation Algebra, the conjecture is that the
finite representation property fails if and only if the signature contains
both composition and negation, or both composition and meet. ([arxiv.org](https://arxiv.org/abs/2111.01213))

A reduct signature is any subset of the operation symbols. The symbols are
indexed from zero within each arity. The constants are the empty relation,
the full relation, and the diagonal; the unary operations are negation and
converse; the binary operations are join, meet, and composition, in those
orders. On a base X, relations are subsets of X × X. Negation is complement
in X × X, converse reverses ordered pairs, join is union, and meet is
intersection. Composition of R with S relates x to z exactly when some y
satisfies x R y and y S z.

An algebra has a nonempty carrier. A representation is an injective map
from that carrier to the relations on a base, preserving every operation
in the chosen signature, including its constants. The image need not
contain all relations on the base. The finite representation property
requires every finite algebra representable on some base to be
representable on a finite base.
-/

namespace OMA.S_arxiv_2111_01213

abbrev Op := Fin 3 ⊕ (Fin 2 ⊕ Fin 3)

abbrev Signature := Set Op

abbrev negation : Op := .inr (.inl 0)

abbrev meet : Op := .inr (.inr 1)

abbrev composition : Op := .inr (.inr 2)

def arity : Op → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

abbrev ReductAlgebra (σ : Signature) (A : Type*) :=
  (o : σ) → (Fin (arity o.val) → A) → A

def concreteOp (X : Type*) :
    (o : Op) → (Fin (arity o) → SetRel X X) → SetRel X X
  | .inl k, _ =>
      if k = 0 then ∅ else if k = 1 then Set.univ else @SetRel.id X
  | .inr (.inl k), r =>
      let R := r (0 : Fin 1)
      if k = 0 then Rᶜ else SetRel.inv R
  | .inr (.inr k), r =>
      let R := r (0 : Fin 2)
      let S := r (1 : Fin 2)
      if k = 0 then R ∪ S
      else if k = 1 then R ∩ S
      else SetRel.comp R S

def HasRepresentation {σ : Signature} {A : Type*}
    (a : ReductAlgebra σ A) (X : Type*) : Prop :=
  ∃ e : A ↪ SetRel X X,
    ∀ (o : σ) (r : Fin (arity o.val) → A),
      e (a o r) = concreteOp X o.val (fun i => e (r i))

def FiniteRepresentationProperty (σ : Signature) : Prop :=
  ∀ (A : Type*) (_ : Nonempty A) (_ : Finite A) (a : ReductAlgebra σ A),
    (∃ X : Type*, HasRepresentation a X) →
      ∃ Y : Type*, Finite Y ∧ HasRepresentation a Y

theorem main :
    ∀ σ : Signature,
      ¬ FiniteRepresentationProperty σ ↔
        (composition ∈ σ ∧ negation ∈ σ) ∨
        (composition ∈ σ ∧ meet ∈ σ) := by
  sorry

end OMA.S_arxiv_2111_01213
