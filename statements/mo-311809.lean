import Mathlib
/-! # Convergence to the probability generating function of a Poisson process
https://mathoverflow.net/questions/311809

For partitions of a set of finite measure, the product converges to the Poisson
PGF as the largest cell mass tends to zero. Equivalently, the quotient tends to 1.
The result holds for any measure, in particular for a Radon measure.
-/
namespace OMA.S_mo_311809
open Filter Topology MeasureTheory

theorem main : ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A : Set Ω)
    (k : ℕ → ℕ) (B : (n : ℕ) → Fin (k n) → Set Ω) (z : ℝ),
    μ A ≠ ⊤ →
    (∀ n i, MeasurableSet (B n i)) →
    (∀ n, Pairwise (fun i j => Disjoint (B n i) (B n j))) →
    (∀ n, (⋃ i, B n i) = A) →
    (∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ i, (μ (B n i)).toReal < δ) →
    let P := fun n => ∏ i, (z + (1-z)*Real.exp (-(μ (B n i)).toReal))
    let L := Real.exp (-(1-z)*(μ A).toReal)
    Tendsto P atTop (𝓝 L) ∧ Tendsto (fun n => P n / L) atTop (𝓝 1) := by sorry
end OMA.S_mo_311809
