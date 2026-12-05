import Mathlib

/-!
# Factoring objects in a category

Source: https://mathoverflow.net/questions/115799
Credit: @marcusbuffett
-/

namespace OMA.S_mo_115799

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits

/-- A candidate consists of two factors and both projections from X. -/
abbrev ProductCandidate {C : Type*} [Category C] (X : C) :=
  Σ A : C, Σ B : C, (X ⟶ A) × (X ⟶ B)

def terminalTest {C : Type*} [Category C] (A : C) : Prop :=
  ∀ X : C, ∃! _f : X ⟶ A, True

def validCandidate {C : Type*} [Category C] {X : C} (c : ProductCandidate X) : Prop :=
  ¬ terminalTest c.1 ∧ ¬ terminalTest c.2.1 ∧
  ∀ (Z : C) (a : Z ⟶ c.1) (b : Z ⟶ c.2.1),
    ∃! m : Z ⟶ X, m ≫ c.2.2.1 = a ∧ m ≫ c.2.2.2 = b

instance candidateDecidable {C : Type*} [Category C] [Fintype C]
    [∀ A B : C, Fintype (A ⟶ B)] [∀ A B : C, DecidableEq (A ⟶ B)]
    {X : C} (c : ProductCandidate X) : Decidable (validCandidate c) := by
  unfold validCandidate terminalTest ExistsUnique
  infer_instance

/-- Exhaustive factorization search using an ordered enumeration of the candidates. -/
def factorSearch {C : Type*} [Category C] [Fintype C]
    [∀ A B : C, Fintype (A ⟶ B)] [∀ A B : C, DecidableEq (A ⟶ B)]
    {X : C} (candidates : List (ProductCandidate X)) : Option (ProductCandidate X) :=
  candidates.find? (fun c => decide (validCandidate c))

/-- The search returns a genuine product cone with nonterminal factors,
or certifies that X has no such factorization. -/
theorem main : ∀ {C : Type*} [Category C] [Fintype C]
    [∀ A B : C, Fintype (A ⟶ B)] [∀ A B : C, DecidableEq (A ⟶ B)]
    (X : C) (candidates : List (ProductCandidate X)), (∀ c, c ∈ candidates) →
    let good (c : ProductCandidate X) :=
      ¬ Nonempty (IsTerminal c.1) ∧ ¬ Nonempty (IsTerminal c.2.1) ∧
        Nonempty (IsLimit (BinaryFan.mk c.2.2.1 c.2.2.2))
    (∀ c : ProductCandidate X, factorSearch candidates = some c → good c) ∧
      (factorSearch candidates = none ↔ ¬ ∃ c : ProductCandidate X, good c) := by
  sorry

end OMA.S_mo_115799
