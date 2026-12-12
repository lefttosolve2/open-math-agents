import Mathlib.Data.Set.Card
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Satisfiability

/-!
# Intersecting the algebraic closure of independent elements

Source: https://mathoverflow.net/questions/81327
Author: Drike (2011-11-19)

Let `G` be a group whose complete first-order theory `T` is simple in the sense of Shelah (no
partitioned formula has the tree property), equipped with non-forking independence, and admitting
generic elements. For a subset `A` of a model `M` and `n : ℕ`, let `acl^n(A)` denote the set of
elements of `M` belonging to some finite `A`-definable subset of `M` of cardinality at most `n`.

Question 1 asks whether `acl^n(a) ∩ acl^n(b) = acl^n(∅)` holds for all independent generic elements
`a, b` over `∅`. Expecting a negative answer to Question 1, Question 2 asks whether for every `T`
and `n` there exists a constant `k : ℕ` (depending only on `T` and `n`) such that
`acl^n(a) ∩ acl^n(b) ⊆ acl^{k * n}(∅)` for all independent generic elements `a, b` over `∅`.
Since `acl^n(∅) ⊆ acl^n(a) ∩ acl^n(b)`, an affirmative answer to Question 1 implies an affirmative
answer to Question 2 (with `k = 1`); `main` formalizes Question 2, so a disproof of `main` refutes
both Question 2 and Question 1.
-/

namespace OMA.S_mo_81327

open FirstOrder FirstOrder.Language

/-- An `L`-structure `M` satisfies the group axioms with respect to the designated identity,
inverse, and multiplication function symbols `oneSym`, `invSym`, `mulSym`. -/
def IsGroupModel {L : Language}
    (oneSym : L.Functions 0) (invSym : L.Functions 1) (mulSym : L.Functions 2)
    (M : Type) [L.Structure M] : Prop :=
  let one : M := Structure.funMap oneSym Fin.elim0
  let inv : M → M := fun x => Structure.funMap invSym ![x]
  let mul : M → M → M := fun x y => Structure.funMap mulSym ![x, y]
  (∀ x y z : M, mul (mul x y) z = mul x (mul y z)) ∧
    (∀ x : M, mul one x = x) ∧
    (∀ x : M, mul x one = x) ∧
    (∀ x : M, mul (inv x) x = one) ∧
    (∀ x : M, mul x (inv x) = one)

/-- Shelah's tree property for a partitioned formula `φ(x; y)` (`m` object variables, `r` parameter
variables) modulo a theory `T`: there exist `k ≥ 2`, a nonempty model `M ⊨ T`, and a tree of
parameter tuples `(b_s)_{s ∈ ω^{<ω}}` such that every finite initial segment of every branch is
consistent in `M` while every level-`s` sibling family `{φ(x; b_{s⌢j}) : j ∈ ω}` is
`k`-inconsistent in `M`. -/
def HasTreeProperty {L : Language} (T : L.Theory) {m r : ℕ}
    (φ : L.BoundedFormula Empty (m + r)) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧
    ∃ (M : Type) (_ : L.Structure M),
      Nonempty M ∧ M ⊨ T ∧
      ∃ b : List ℕ → Fin r → M,
        (∀ (η : ℕ → ℕ) (h : ℕ), ∃ x : Fin m → M,
          ∀ i < h,
            φ.Realize Empty.elim (Fin.addCases x (b ((List.range (i + 1)).map η)))) ∧
        (∀ (s : List ℕ) (S : Finset ℕ), S.card = k →
          ¬ ∃ x : Fin m → M,
            ∀ j ∈ S, φ.Realize Empty.elim (Fin.addCases x (b (s ++ [j]))))

/-- A first-order theory `T` is simple (in the sense of Shelah) if no partitioned formula has the
tree property modulo `T`. -/
def IsSimpleTheory {L : Language} (T : L.Theory) : Prop :=
  ∀ (m r : ℕ) (φ : L.BoundedFormula Empty (m + r)), ¬ HasTreeProperty T φ

/-- Two `r`-tuples `u, v` in an `L`-structure `M` have the same complete type over `A ⊆ M`. -/
def SameTypeOver (L : Language) (M : Type) [L.Structure M] (A : Set M) {r : ℕ}
    (u v : Fin r → M) : Prop :=
  ∀ (s : ℕ) (a : Fin s → M), (∀ i : Fin s, a i ∈ A) →
    ∀ ψ : L.BoundedFormula Empty (r + s),
      ψ.Realize Empty.elim (Fin.addCases u a) ↔ ψ.Realize Empty.elim (Fin.addCases v a)

/-- A formula `φ(x; c)` divides over `A ⊆ M` if in some elementary extension `N` of `M` there are
`k ≥ 1` and an infinite sequence `(seq i)_{i ∈ ℕ}` of realizations of `tp(c / A)` such that
`{φ(x; seq i) : i ∈ ℕ}` is `k`-inconsistent. -/
def DividesOver {L : Language} (M : Type) [L.Structure M] (A : Set M) {m r : ℕ}
    (φ : L.BoundedFormula Empty (m + r)) (c : Fin r → M) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧
    ∃ (N : Type) (_ : L.Structure N) (e : M ↪ₑ[L] N) (seq : ℕ → Fin r → N),
      (∀ i : ℕ, SameTypeOver L N (e '' A) (seq i) (e ∘ c)) ∧
      (∀ S : Finset ℕ, S.card = k →
        ¬ ∃ x : Fin m → N, ∀ i ∈ S, φ.Realize Empty.elim (Fin.addCases x (seq i)))

/-- A formula `φ(x; c)` forks over `A ⊆ M` if in some elementary extension `N` of `M` it implies
(across all further elementary extensions `N'` of `N`) a finite disjunction of formulas that each
divide over `A`. -/
def ForksOver {L : Language} (M : Type) [L.Structure M] (A : Set M) {m r : ℕ}
    (φ : L.BoundedFormula Empty (m + r)) (c : Fin r → M) : Prop :=
  ∃ (N : Type) (_ : L.Structure N) (e : M ↪ₑ[L] N)
    (t : ℕ) (rs : Fin t → ℕ)
    (ψ : (j : Fin t) → L.BoundedFormula Empty (m + rs j))
    (d : (j : Fin t) → Fin (rs j) → N),
      (∀ (N' : Type) (_ : L.Structure N') (e' : N ↪ₑ[L] N') (x : Fin m → N'),
        φ.Realize Empty.elim (Fin.addCases x (e' ∘ e ∘ c)) →
          ∃ j : Fin t, (ψ j).Realize Empty.elim (Fin.addCases x (e' ∘ d j))) ∧
      (∀ j : Fin t, DividesOver N (e '' A) (ψ j) (d j))

/-- Non-forking independence `a ⌣_A b` in `M`: no formula in `tp(a / A ∪ {b})` forks over `A`. -/
def IsIndependentOver (L : Language) (M : Type) [L.Structure M] (A : Set M)
    (a b : M) : Prop :=
  ∀ (r : ℕ) (c : Fin r → M), (∀ i : Fin r, c i ∈ A ∪ {b}) →
    ∀ φ : L.BoundedFormula Empty (1 + r),
      φ.Realize Empty.elim (Fin.addCases ![a] c) → ¬ ForksOver M A φ c

/-- An element `a` of a group `G` is (left-)generic over `∅` if in every elementary extension `N`
of `G` and for every `g : N` with `a ⌣_∅ g`, the left translate `g * a` satisfies `g * a ⌣_∅ g`
(in any group with a simple theory, left-genericity and right-genericity coincide). -/
def IsGenericElement {L : Language} (mulSym : L.Functions 2)
    (G : Type) [L.Structure G] (a : G) : Prop :=
  ∀ (N : Type) (_ : L.Structure N) (e : G ↪ₑ[L] N) (g : N),
    IsIndependentOver L N ∅ (e a) g →
      IsIndependentOver L N ∅ (Structure.funMap mulSym ![g, e a]) g

/-- A subset `D ⊆ M` is `A`-definable (with parameters from `A`). -/
def IsDefinableOver (L : Language) (M : Type) [L.Structure M] (A : Set M) (D : Set M) : Prop :=
  ∃ (r : ℕ) (φ : L.BoundedFormula Empty (1 + r)) (c : Fin r → M),
    (∀ i : Fin r, c i ∈ A) ∧
    D = {x : M | φ.Realize Empty.elim (Fin.addCases ![x] c)}

/-- Bounded algebraic closure `acl^n(A)`: the set of elements of `M` belonging to a finite
`A`-definable subset of `M` of size at most `n`. -/
def aclN (L : Language) (M : Type) [L.Structure M] (A : Set M) (n : ℕ) : Set M :=
  {x : M | ∃ D : Set M, IsDefinableOver L M A D ∧ D.Finite ∧ D.ncard ≤ n ∧ x ∈ D}

/-- Question 2 of MO 81327: for every complete simple first-order theory `T` of groups admitting
generic elements and every `n : ℕ`, does there exist a constant `k : ℕ` (depending only on `T` and
`n`) such that `acl^n(a) ∩ acl^n(b) ⊆ acl^{k * n}(∅)` for all independent generic elements `a, b`
over `∅`? -/
theorem main :
    ∀ (L : Language.{0, 0})
      (oneSym : L.Functions 0) (invSym : L.Functions 1) (mulSym : L.Functions 2)
      (T : L.Theory),
      T.IsComplete →
      (∀ (M : Type) [L.Structure M], Nonempty M → M ⊨ T →
        IsGroupModel oneSym invSym mulSym M) →
      IsSimpleTheory T →
      (∃ (G : Type) (_ : L.Structure G),
        Nonempty G ∧ G ⊨ T ∧ ∃ g : G, IsGenericElement mulSym G g) →
      ∀ n : ℕ, ∃ k : ℕ,
        ∀ (G : Type) [L.Structure G], Nonempty G → G ⊨ T →
          ∀ a b : G,
            IsGenericElement mulSym G a →
            IsGenericElement mulSym G b →
            IsIndependentOver L G ∅ a b →
            aclN L G {a} n ∩ aclN L G {b} n ⊆ aclN L G ∅ (k * n) := by
  sorry

end OMA.S_mo_81327
