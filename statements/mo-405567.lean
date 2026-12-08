import Mathlib

/-!
# Is this internalization of a bijection between a set and its powerset possible?

Source: https://mathoverflow.net/questions/405567
Credit: @bufoproover

Is it consistent to add a partial unary function symbol j to ZF and assert
that, for some limit ordinal α, j is a bijection from Vα onto V(α+1), and
that for every set A both of the following collections are sets?
* {{j(m), j(n)} | {n, m} ∈ A}
* {{n, m} | {j(m), j(n)} ∈ A}

Here a limit ordinal is a nonzero ordinal with no greatest element. The
cumulative hierarchy starts with the empty set at stage zero, takes
powersets at successor stages, and takes unions at limit stages.
The pairs in the two collections are unordered, with {m, m} = {m}.
Both collections range over m and n in the domain of j, and A ranges
over all sets of the model.

Consistency is stated as existence of a first-order model, not necessarily
transitive or externally well-founded. The three assertions are added to
the original ZF axioms: Replacement and Separation range over formulas
in the pure membership language. The graph of j is an interpretation of
the added symbol, not a set required to exist in the model.
-/

namespace OMA.S_mo_405567

abbrev membershipLanguage : FirstOrder.Language :=
  { Functions := fun _ => Empty
    Relations := fun n => PLift (n = 2) }

variable {M : Type} (E : M → M → Prop)

def membershipStructure : membershipLanguage.Structure M where
  funMap f _ := nomatch f
  RelMap r xs := E (xs (Fin.cast r.down.symm 0)) (xs (Fin.cast r.down.symm 1))

def isEmptySet (a : M) : Prop :=
  ∀ x : M, ¬ E x a

def isUnorderedPair (p x y : M) : Prop :=
  ∀ z : M, E z p ↔ z = x ∨ z = y

def isSuccessorSet (a b : M) : Prop :=
  ∀ x : M, E x b ↔ E x a ∨ x = a

def isPowerSet (a b : M) : Prop :=
  ∀ x : M, E x b ↔ ∀ y : M, E y x → E y a

def modelsZF : Prop :=
  letI : membershipLanguage.Structure M := membershipStructure E
  (∀ a b : M, (∀ x : M, E x a ↔ E x b) → a = b) ∧
  (∃ a : M, isEmptySet E a) ∧
  (∀ x y : M, ∃ p : M, isUnorderedPair E p x y) ∧
  (∀ a : M, ∃ b : M, ∀ x : M, E x b ↔ ∃ y : M, E y a ∧ E x y) ∧
  (∀ a : M, ∃ b : M, isPowerSet E a b) ∧
  (∃ i z : M, isEmptySet E z ∧ E z i ∧
    ∀ x : M, E x i → ∃ y : M, E y i ∧ isSuccessorSet E x y) ∧
  (∀ a : M, (∃ x : M, E x a) →
    ∃ x : M, E x a ∧ ∀ y : M, E y a → ¬ E y x) ∧
  (∀ (n : ℕ) (φ : membershipLanguage.BoundedFormula (Fin n) 1)
      (params : Fin n → M) (a : M),
    ∃ b : M, ∀ x : M, E x b ↔ E x a ∧ φ.Realize params ![x]) ∧
  (∀ (n : ℕ) (φ : membershipLanguage.BoundedFormula (Fin n) 2)
      (params : Fin n → M) (a : M),
    let R : M → M → Prop := fun x y => φ.Realize params ![x, y]
    (∀ x : M, E x a → ∃! y : M, R x y) →
      ∃ b : M, ∀ y : M, E y b ↔ ∃ x : M, E x a ∧ R x y)

def isTransitiveSet (a : M) : Prop :=
  ∀ x y : M, E x y → E y a → E x a

def isLimitOrdinal (a : M) : Prop :=
  isTransitiveSet E a ∧
  (∀ x : M, E x a → isTransitiveSet E x) ∧
  (∃ x : M, E x a) ∧
  (∀ x : M, E x a → ∃ y : M, E y a ∧ E x y)

def isOrderedPair (p x y : M) : Prop :=
  ∃ s t : M, isUnorderedPair E s x x ∧ isUnorderedPair E t x y ∧
    isUnorderedPair E p s t

def graphValue (f x y : M) : Prop :=
  ∃ p : M, E p f ∧ isOrderedPair E p x y

def isHierarchyLevel (a v : M) : Prop :=
  ∃ d f : M, isSuccessorSet E a d ∧
    (∀ i : M, E i d → ∃! w : M, graphValue E f i w) ∧
    (∀ p : M, E p f → ∃ i w : M, E i d ∧ isOrderedPair E p i w) ∧
    graphValue E f a v ∧
    (∀ i w : M, E i d → graphValue E f i w →
      (isEmptySet E i → isEmptySet E w) ∧
      (∀ k u : M, E k d → isSuccessorSet E k i →
        graphValue E f k u → isPowerSet E u w) ∧
      (isLimitOrdinal E i → ∀ x : M, E x w ↔
        ∃ k u : M, E k i ∧ graphValue E f k u ∧ E x u))

def isBijectionGraph (J : M → M → Prop) (a b : M) : Prop :=
  (∀ x y : M, J x y → E x a ∧ E y b) ∧
  (∀ x : M, E x a → ∃! y : M, J x y) ∧
  (∀ y : M, E y b → ∃! x : M, J x y)

def pairGraph (J : M → M → Prop) (p q : M) : Prop :=
  ∃ m n u v : M, isUnorderedPair E p m n ∧ J m u ∧ J n v ∧
    isUnorderedPair E q u v

theorem main :
    ∃ (M : Type) (E J : M → M → Prop),
      modelsZF E ∧
      (∃ a v w : M, isLimitOrdinal E a ∧ isHierarchyLevel E a v ∧
        isPowerSet E v w ∧ isBijectionGraph E J v w) ∧
      (∀ A : M, ∃ B : M, ∀ q : M, E q B ↔
        ∃ p : M, E p A ∧ pairGraph E J p q) ∧
      (∀ A : M, ∃ B : M, ∀ p : M, E p B ↔
        ∃ q : M, E q A ∧ pairGraph E J p q) := by
  sorry

end OMA.S_mo_405567
