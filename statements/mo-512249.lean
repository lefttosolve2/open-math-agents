import Mathlib

/-!
# Bi-Lipschitz copy of positive measure rectangle

Source: https://mathoverflow.net/questions/512249
Credit: @ssepic

The question: let `K` be a compact subset of `ℝ²` with positive (2-dimensional) Lebesgue
measure. Is it true that `K` contains a bi-Lipschitz copy of a set of the form `A × B`, where
`A` and `B` are subsets of `ℝ` of positive (1-dimensional) Lebesgue measure? (The post notes
that asking for `A × B ⊆ K` itself fails: a rotated product of two fat Cantor sets is a
counterexample.)

Formalization notes:
* The plane is `ℝ × ℝ` with `volume`, the product of the Lebesgue measures, i.e. 2-dimensional
  Lebesgue measure. Its metric is the max-metric; it is bi-Lipschitz equivalent to the Euclidean
  one, so the notion of "bi-Lipschitz copy" does not depend on this choice.
* "Positive Lebesgue measure subsets" are read as Lebesgue measurable sets `A`, `B` with
  `0 < volume A`, `0 < volume B`.
* A bi-Lipschitz copy of `A × B` inside `K` is the image `f '' (A ×ˢ B) ⊆ K` of a map `f` that
  is bi-Lipschitz on `A ×ˢ B`: for some constant `C > 0`,
  `dist x y ≤ C * dist (f x) (f y)` and `dist (f x) (f y) ≤ C * dist x y` for all
  `x, y ∈ A ×ˢ B`.
* The statement is the affirmative answer ("it is true").
-/

namespace OMA.S_mo_512249

open MeasureTheory

/-- `f` is bi-Lipschitz on `S`, with constant `C` in both directions. -/
def BiLipschitzOn (f : ℝ × ℝ → ℝ × ℝ) (S : Set (ℝ × ℝ)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, ∀ y ∈ S,
    dist x y ≤ C * dist (f x) (f y) ∧ dist (f x) (f y) ≤ C * dist x y

/-- Every compact `K ⊆ ℝ²` of positive Lebesgue measure contains a bi-Lipschitz image of a
product `A × B` of two Lebesgue measurable subsets of `ℝ` of positive measure. -/
theorem main :
    ∀ K : Set (ℝ × ℝ), IsCompact K → 0 < volume K →
      ∃ A B : Set ℝ, MeasurableSet A ∧ MeasurableSet B ∧ 0 < volume A ∧ 0 < volume B ∧
        ∃ f : ℝ × ℝ → ℝ × ℝ, BiLipschitzOn f (A ×ˢ B) ∧ f '' (A ×ˢ B) ⊆ K := by
  sorry

end OMA.S_mo_512249
