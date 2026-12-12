import Mathlib

/-!
# The Baire Boolean ring question under opposite set-theoretic hypotheses

Source: https://mathoverflow.net/questions/510658
Credit: @czm111111

Two ZFC implications for the question about independence and forcing axioms.

* Under CH there is such a ring, even with failure of SCP.
* Under specialness of wide Aronszajn trees, the existence of such a
  ring implies a weak Kurepa tree. So under specialness and no weak
  Kurepa trees there is no such ring, even allowing SCP.

These are the combinatorial sides of the relative independence answer.
For interpretation, PFA implies specialization and rules out weak Kurepa
trees. See Cox–Krueger, *Indestructible guessing models and the continuum*,
§4, and Honzík–Lambie-Hanson–Stejskalová, arXiv:2208.02684.
The forcing implications and consistency results themselves are external background.

Trees are represented by families of sets ordered by reverse inclusion.
Predecessors including the node form a countable well-order. A long
branch is a predecessor-closed uncountable chain. No level-width bound
beyond the total size bound is imposed.
-/

noncomputable section
open Set Cardinal

namespace OMA.S_mo_510658

variable (A : Type) [NonUnitalCommRing A]

def ball (a i : A) : Set A := {b | b * i = a * i}

abbrev tau : TopologicalSpace A :=
  TopologicalSpace.generateFrom {s | ∃ a i : A, s = ball A a i}

def Good : Prop :=
  (∀ a : A, a * a = a) ∧ #A = ℵ_ 1 ∧
  (∀ i : A, ∃ a : A, a * i ≠ a) ∧
  (∀ C : Set A, C.Countable → ∃ i : A, ∀ a ∈ C, a * i = a) ∧
  @BaireSpace A (tau A)

def SCP : Prop :=
  ∀ f : ℕ → A, (∀ n, f n ≠ 0) → (∀ m n, m ≠ n → f m * f n = 0) →
    ∃ M : Set ℕ, M.Infinite ∧ ∃ b : A,
      (∀ n ∈ M, f n * b = f n) ∧
      ∀ c : A, (∀ n ∈ M, f n * c = f n) → b * c = b

def Tree {X : Type} (T : Set (Set X)) : Prop :=
  #T ≤ ℵ_ 1 ∧ ∀ U ∈ T,
    let p := {V ∈ T | U ⊆ V}
    p.Countable ∧ IsChain (· ⊆ ·) p ∧
    ∀ s ⊆ p, s.Nonempty → ∃ V ∈ s, ∀ W ∈ s, W ⊆ V

def Long {X : Type} (T b : Set (Set X)) : Prop :=
  b ⊆ T ∧ ¬b.Countable ∧ IsChain (· ⊆ ·) b ∧
  ∀ U ∈ b, ∀ V ∈ T, U ⊆ V → V ∈ b

def WeakKurepa : Prop :=
  ∃ (X : Type) (T : Set (Set X)), Tree T ∧ ℵ_ 1 < #{b | Long T b}

def Specialization : Prop :=
  ∀ (X : Type) (T : Set (Set X)), Tree T →
    (∀ s ⊆ T, IsChain (· ⊆ ·) s → s.Countable) →
    ∃ c : Set X → ℕ, ∀ U ∈ T, ∀ V ∈ T, U ⊆ V → c U = c V → U = V

theorem main :
    (𝔠 = ℵ_ (1 : Ordinal.{0}) →
      ∃ (R : Type) (_ : NonUnitalCommRing R), Good R ∧ ¬ SCP R) ∧
    (Specialization → (∃ (R : Type) (_ : NonUnitalCommRing R), Good R) → WeakKurepa) := by
  sorry

end OMA.S_mo_510658
end
