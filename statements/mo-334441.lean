import Mathlib

/-!
# Metric decomposition for a Killing coordinate

The answer to MathOverflow question 334441 identifies the coefficients of a
metric invariant under vertical translations on a product. The tangent
space at (t,x) is represented by the real line times the horizontal fiber
at x. The vertical coefficient is one exactly when the Killing field is unit.
https://mathoverflow.net/questions/334441
-/

namespace OMA.S_mo_334441

theorem main : ∀ (X : Type) (E : X → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    (g : ℝ → (x : X) → (ℝ × E x) →ₗ[ℝ] (ℝ × E x) →ₗ[ℝ] ℝ),
    (∀ t x, g t x = g 0 x) →
    (∀ t x u v, g t x u v = g t x v u) →
    (∀ t x u, u ≠ 0 → 0 < g t x u u) →
    ∃ (f : X → ℝ) (η : (x : X) → E x →ₗ[ℝ] ℝ)
      (h : (x : X) → E x →ₗ[ℝ] E x →ₗ[ℝ] ℝ),
      (∀ x, 0 < f x) ∧
      (∀ x u v, h x u v = h x v u) ∧
      (∀ x u, u ≠ 0 → 0 < h x u u) ∧
      (∀ t x a b u v,
        g t x (a, u) (b, v) = a * b * f x + a * η x v + b * η x u + h x u v) ∧
      ((∀ x, f x = 1) ↔ ∀ t x, g t x (1, 0) (1, 0) = 1) := by
  sorry

end OMA.S_mo_334441
