import Mathlib

/-!
MathOverflow 145699 asks for a polynomial times exponential bound for a
symmetric canonical product with any exponent above its upper uniform density.
https://mathoverflow.net/questions/145699

The statement uses the interval-count normalization in the question.
It assumes the product converges at every complex argument.
-/

open Filter Set
open scoped Topology

namespace OMA.S_mo_145699

noncomputable def maxIntervalCount (Λ : Set ℝ) (r : ℝ) : ℝ :=
  ⨆ x : ℝ, ((Λ ∩ Icc x (x + r)).ncard : ℝ)

noncomputable def cutoffProduct (Λ : Set ℝ) (z : ℂ) (R : ℝ) : ℂ :=
  ∏ᶠ t ∈ Λ ∩ {x | 0 < |x| ∧ |x| < R}, (1 - z / (t : ℂ))

theorem main : ∀ (Λ : Set ℝ) (δ a : ℝ) (f : ℂ → ℂ),
    Λ.Infinite → 0 ∈ Λ → (∀ x y, (Λ ∩ Icc x y).Finite) →
    (∀ r : ℝ, 0 < r → BddAbove (range fun x : ℝ =>
      ((Λ ∩ Icc x (x + r)).ncard : ℝ))) →
    Tendsto (fun r => maxIntervalCount Λ r / r) atTop (𝓝 δ) →
    (∀ z, Tendsto (cutoffProduct Λ z) atTop (𝓝 (f z))) →
    δ < a →
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℝ,
      ∀ z : ℂ, ‖f z‖ ≤ C * (‖z‖ + 1) ^ m * Real.exp (a * |z.im|) := by
  sorry

end OMA.S_mo_145699
