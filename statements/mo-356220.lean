import Mathlib

/-!
# Monotone subsets of uncountable plane sets

Source: https://mathoverflow.net/questions/356220
Credit: @romechenko

Horizontal pairs belong to the upward class and vertical pairs to the
downward class. The continuum-size construction avoids the graphs of
monotone functions by transfinite recursion. The two set-theoretic
hypotheses are explicit in the last two implications.
-/

namespace OMA.S_mo_356220

abbrev Plane := ℝ × ℝ

def Upward (S : Set Plane) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    x.1 ≠ y.1 ∧ 0 ≤ (y.2 - x.2) / (y.1 - x.1)

def Downward (S : Set Plane) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    x.1 = y.1 ∨ (y.2 - x.2) / (y.1 - x.1) < 0

def IsException (S : Set Plane) : Prop :=
  ¬ S.Countable ∧
  (∀ T : Set Plane, T ⊆ S → (Upward T ∨ Downward T) → T.Countable) ∧
  ∃ A B : Set Plane, A ⊆ S ∧ B ⊆ S ∧
    A.Countable ∧ A.Infinite ∧ B.Countable ∧ B.Infinite ∧ Upward A ∧ Downward B

/-- Every open graph on a separable metric space has an uncountable clique
or a countable cover by independent sets. -/
def OpenColoringAxiom : Prop :=
  ∀ (X : Type) [MetricSpace X] [SecondCountableTopology X] (R : X → X → Prop),
    IsOpen {xy : X × X | R xy.1 xy.2} →
    (∀ x : X, ¬ R x x) → (∀ x y : X, R x y → R y x) →
    (∃ C : Set X, ¬ C.Countable ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → R x y) ∨
    (∃ C : ℕ → Set X, (⋃ n, C n) = Set.univ ∧
      ∀ n : ℕ, ∀ x ∈ C n, ∀ y ∈ C n, x ≠ y → ¬ R x y)

theorem main :
    (∃ S : Set Plane, Cardinal.mk S = Cardinal.continuum ∧
      ∀ T : Set Plane, T ⊆ S → (Upward T ∨ Downward T) →
        Cardinal.mk T < Cardinal.continuum) ∧
    (Cardinal.continuum = Cardinal.aleph 1 → ∃ S : Set Plane, IsException S) ∧
    (OpenColoringAxiom → ¬ ∃ S : Set Plane, IsException S) := by
  sorry

end OMA.S_mo_356220
