import Mathlib

/-!
# Measurable selection of the subdifferential of a convex function

Source: https://mathoverflow.net/questions/496033 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: let `(X, Σ)` be a measurable space and let `f : X × ℝ^n → ℝ` be measurable for the
product of `Σ` and the Borel sigma-algebra, such that `y ↦ f (x, y)` is convex for every `x`.
Is there a map `g : X × ℝ^n → ℝ^n`, measurable for the same product sigma-algebra, such that
`g (x, y)` lies in the subdifferential of `f (x, ·)` at `y` for every `(x, y)`?

`main` states the affirmative answer; a disproof would answer no.

Formalization notes.
* `ℝ^n` is `Fin n → ℝ`; its product measurable space is the Borel sigma-algebra, and the
  measurable space on `X × (Fin n → ℝ)` is the product sigma-algebra.
* `v` lies in the subdifferential of a convex function `φ` at `y` when
  `φ y + ⟨v, z - y⟩ ≤ φ z` for every `z`; the pairing is the dot product `⬝ᵥ`.
* `X` is an arbitrary measurable space, with no measure and no completeness assumption, as asked.
-/

universe u

namespace OMA.S_mo_496033

theorem main : ∀ (X : Type u) [MeasurableSpace X] (n : ℕ) (f : X × (Fin n → ℝ) → ℝ),
    Measurable f → (∀ x : X, ConvexOn ℝ Set.univ (fun y : Fin n → ℝ => f (x, y))) →
    ∃ g : X × (Fin n → ℝ) → (Fin n → ℝ), Measurable g ∧
      ∀ (x : X) (y z : Fin n → ℝ), f (x, y) + g (x, y) ⬝ᵥ (z - y) ≤ f (x, z) := by
  sorry

end OMA.S_mo_496033
