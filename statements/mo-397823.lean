import Mathlib

/-! Source: https://mathoverflow.net/questions/397823 -/

namespace OMA.S_mo_397823

open scoped BigOperators

noncomputable def coordinate (N : ℕ) (i : Fin (2 * N + 1)) : ℝ := ((i : ℕ) - (N : ℝ)) / N

noncomputable def objective {I : Type*} [Fintype I] (e q : I → ℝ) : ℝ :=
  ∑ i, (e i - Real.log (q i)) * q i

/-- The entropy-regularized optimization with prescribed mean reduces to a scalar exponential equation. -/
theorem main : ∀ (N : ℕ), 0 < N → ∀ (e : Fin (2 * N + 1) → ℝ) (x : ℝ), -1 < x → x < 1 →
    ∃ t : ℝ, let w := fun i => Real.exp (e i + t * (coordinate N i - x))
              let p := fun i => w i / ∑ j, w j
              (∑ i, (coordinate N i - x) * w i) = 0 ∧
              (∀ i, 0 < p i) ∧ (∑ i, p i) = 1 ∧ (∑ i, coordinate N i * p i) = x ∧
                ∀ q : Fin (2 * N + 1) → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 →
                  (∑ i, coordinate N i * q i) = x → objective e q ≤ objective e p := by sorry

end OMA.S_mo_397823
