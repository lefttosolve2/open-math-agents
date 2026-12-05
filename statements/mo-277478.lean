import Mathlib

/-!
# Splitting a random variable with a prescribed joint law

Source: https://mathoverflow.net/questions/277478
Credit: Raymond F. (MathOverflow question); uses disintegration and
Kallenberg's randomization lemma.

Every probability law on a nonempty finite real vector space can be
sampled conditionally on the sum of its coordinates. A single uniform
variable provides the independent randomness on a product extension
of the original probability space. The splitter can be corrected on
the exceptional set to make its coordinates sum to the prescribed
input at every pair of inputs.
-/

namespace OMA.S_mo_277478

open MeasureTheory

def total {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, x i

noncomputable def uniformUnit : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

theorem main :
    ∀ (n : ℕ) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ], 0 < n →
      ∃ split : ℝ × ℝ → (Fin n → ℝ),
        Measurable split ∧
        (∀ y u : ℝ, total (split (y, u)) = y) ∧
        Measure.map split ((Measure.map total μ).prod uniformUnit) = μ := by
  sorry

end OMA.S_mo_277478
