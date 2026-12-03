import Mathlib

/-!
# Is there a better function (linear or even a projection)?

Source: https://mathoverflow.net/questions/129486
Credit: @para1lel

The two questions concern linear maps and coordinate projections, first for an arbitrary
continuous map and then for the inclusion of a subset of Euclidean space.
-/

namespace OMA.S_mo_129486

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A common strict upper bound below ε expresses uniform distance less than ε,
including for maps on a noncompact domain. -/
def HasEssentialValue {X : Type*} [TopologicalSpace X] {n : ℕ} (f : X → E n) : Prop :=
  ∃ y : E n, ∃ ε : ℝ, 0 < ε ∧ ∀ g : C(X, E n),
    (∃ r : ℝ, r < ε ∧ ∀ x, dist (g x) (f x) ≤ r) → y ∈ Set.range g

/-- An embedding of coordinate indices enumerates the selected n-element subset. -/
def HasReplacements {X : Type*} [TopologicalSpace X] {m n : ℕ} (f : X → E m) : Prop :=
  (∃ L : E m →ₗ[ℝ] E n, HasEssentialValue (fun x => L (f x))) ∧
  (∃ c : Fin n ↪ Fin m, HasEssentialValue (n := n)
    (fun x => WithLp.toLp 2 (fun i => f x (c i))))

/-- Lebesgue covering dimension at least n. A finite open cover witnesses failure
of the refinement property for dimension at most n − 1. -/
def DimAtLeast (X : Type*) [TopologicalSpace X] (n : ℕ) : Prop :=
  ∃ U : Finset (Set X), (∀ u ∈ U, IsOpen u) ∧ (∀ x, ∃ u ∈ U, x ∈ u) ∧
    ∀ V : Finset (Set X), (∀ v ∈ V, IsOpen v) → (∀ x, ∃ v ∈ V, x ∈ v) →
      (∀ v ∈ V, ∃ u ∈ U, v ⊆ u) → ∃ x : X, n < {v ∈ (V : Set (Set X)) | x ∈ v}.ncard

theorem main :
    (∀ (X : Type*) [TopologicalSpace X] (n m : ℕ), n < m →
      ∀ (f : C(X, E m)) (φ : C(E m, E n)), HasEssentialValue (fun x => φ (f x)) →
        HasReplacements (n := n) f) ∧
    (∀ n m : ℕ, n < m → ∀ S : Set (E m), DimAtLeast S n →
      HasReplacements (n := n) (fun x : S => x.val)) := by
  sorry

end OMA.S_mo_129486

