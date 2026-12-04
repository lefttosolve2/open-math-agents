import Mathlib

/-!
# Continuous affine functions on Bauer sub-simplices

Source: https://mathoverflow.net/questions/65867
Question: Wolfgang Loehr. Formalization: ANaka.

This states the primary extension question, in its equivalent integral form.
By the Riesz representation theorem, Radon probability measures on a compact
Hausdorff space are exactly the positive normalized functionals on C(X, R).
We use this representation with the weak-star topology. No metrizability is
assumed. A Bauer simplex has compact extreme boundary and a unique Radon
probability measure on that boundary representing each of its points.
The barycenter equations below test against all continuous functions on X.
The later question about extending an entire affine homeomorphism is separate.
-/

open MeasureTheory

namespace OMA.S_mo_65867

abbrev Ambient (X : Type) [TopologicalSpace X] [CompactSpace X] :=
  WeakDual ℝ C(X, ℝ)

def probabilities (X : Type) [TopologicalSpace X] [CompactSpace X] :
    Set (Ambient X) :=
  {μ | μ (1 : C(X, ℝ)) = 1 ∧
    ∀ f : C(X, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ μ f}

def IsBauer (X : Type) [TopologicalSpace X] [CompactSpace X]
    (S : Set (Ambient X)) : Prop :=
  S.Nonempty ∧ IsCompact S ∧ Convex ℝ S ∧ IsCompact (S.extremePoints ℝ) ∧
    (letI : MeasurableSpace (S.extremePoints ℝ) := borel (S.extremePoints ℝ)
     ∀ p ∈ S, ∃! μ : Measure (S.extremePoints ℝ),
       IsProbabilityMeasure μ ∧ μ.Regular ∧
         ∀ f : C(X, ℝ), (∫ e, e.val f ∂μ) = p f)

def AffineOn (X : Type) [TopologicalSpace X] [CompactSpace X]
    (S : Set (Ambient X)) (F : Ambient X → ℝ) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    F (a • p + b • q) = a * F p + b * F q

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (S : Set (Ambient X)), S ⊆ probabilities X → IsBauer X S →
      ∀ F : Ambient X → ℝ, ContinuousOn F S → AffineOn X S F →
        ∃ f : C(X, ℝ), ∀ μ ∈ S, F μ = μ f := by
  sorry

end OMA.S_mo_65867
