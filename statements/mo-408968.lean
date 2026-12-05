import Mathlib

/-! Source: https://mathoverflow.net/questions/408968 -/

namespace OMA.S_mo_408968

open Set MeasureTheory
open scoped BigOperators

abbrev Plane := ℝ × ℝ

noncomputable def area (S : Set Plane) : ℝ := volume.real S

def partition {n : ℕ} (C : Set Plane) (P : Fin n → Set Plane) : Prop :=
  (∀ i, Convex ℝ (P i) ∧ MeasurableSet (P i)) ∧
  Pairwise (fun i j => AEDisjoint volume (P i) (P j)) ∧ (⋃ i, P i) = C

noncomputable def cappedArea (S : Set Plane) : ℝ := min (area S) 1

noncomputable def squaredArea (S : Set Plane) : ℝ := area S ^ 2

/-- Capped area can have unequal minimax scores in a convex partition. Squared area forces equality in every minimum-average partition, and parallel cuts attain that minimum. -/
theorem main : (∃ (C : Set Plane) (P : Fin 2 → Set Plane), Convex ℝ C ∧ partition C P ∧
  (∀ Q : Fin 2 → Set Plane, partition C Q →
    max (cappedArea (P 0)) (cappedArea (P 1)) ≤ max (cappedArea (Q 0)) (cappedArea (Q 1))) ∧
  cappedArea (P 0) ≠ cappedArea (P 1)) ∧
(∀ (C : Set Plane) (n : ℕ), Convex ℝ C → MeasurableSet C → Bornology.IsBounded C →
  0 < area C → 0 < n →
  (∃ P : Fin n → Set Plane, partition C P ∧ ∀ i, area (P i) = area C / n) ∧
  ∀ P : Fin n → Set Plane, partition C P →
    (∀ Q : Fin n → Set Plane, partition C Q →
      (∑ i, squaredArea (P i)) ≤ ∑ i, squaredArea (Q i)) →
    ∀ i j, squaredArea (P i) = squaredArea (P j)) := by sorry

end OMA.S_mo_408968
