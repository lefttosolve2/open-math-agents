import Mathlib

/-!
# Descriptive complexity of parafinite congruences

Source https://mathoverflow.net/questions/459636

An algebra has finitely many operation symbols of finite arity. Its
congruences are coded by Boolean tables in the product topology. Unary
contexts are compositions of elementary translations, obtained by fixing
every argument of a basic operation except one. Equality under all unary
contexts is the largest congruence contained in the equality relation of
a coloring. A finite coloring therefore expresses the finite-index
equivalence relation in the definition of parafiniteness.
-/

namespace OMA.S_mo_459636

/-- An algebra in a finite finitary signature. -/
structure AlgebraOn (α : Type) where
  size : ℕ
  arity : Fin size → ℕ
  op : (j : Fin size) → (Fin (arity j) → α) → α

abbrev Code (α : Type) := α → α → Bool

/-- An equivalence relation preserved by every basic operation. -/
def IsCong {α : Type} (A : AlgebraOn α) (r : Code α) : Prop :=
  Equivalence (fun a b => r a b = true) ∧
    ∀ j x y, (∀ i, r (x i) (y i) = true) → r (A.op j x) (A.op j y) = true

/-- Unary contexts with parameters from the carrier. -/
inductive Context {α : Type} (A : AlgebraOn α) : (α → α) → Prop
  | id : Context A id
  | step (j : Fin A.size) (x : Fin (A.arity j) → α) (i : Fin (A.arity j))
      {t : α → α} (ht : Context A t) :
      Context A ((fun a => A.op j (Function.update x i a)) ∘ t)

/-- The relation of indistinguishability under some finite coloring. -/
def Para {α : Type} (A : AlgebraOn α) (r : Code α) : Prop :=
  ∃ (m : ℕ) (c : α → Fin m), ∀ a b,
    r a b = true ↔ ∀ t, Context A t → c (t a) = c (t b)

/-- The set of parafinite congruences, with the topology of Boolean tables. -/
def ParaSet {α : Type} (A : AlgebraOn α) : Set (Code α) :=
  {r | IsCong A r ∧ Para A r}

/-- A countable union of closed sets. -/
def IsFσ {X : Type} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n

theorem main :
    (∀ A : AlgebraOn ℕ, @MeasurableSet (Code ℕ) (borel (Code ℕ)) (ParaSet A)) ∧
    (∃ A : AlgebraOn ℕ, ¬ IsFσ (ParaSet A)) := by
  sorry

end OMA.S_mo_459636
