import Mathlib
/-! # When are solutions to a set of multi-variate quadratic equations isolated points?
https://mathoverflow.net/questions/477476 -/
namespace OMA.S_mo_477476
abbrev V (n : ℕ) := Fin n → ℝ
noncomputable def quad {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) (x y : V n) : V n :=
  fun i => ∑ j, ∑ k, A i j k * x j * y k
noncomputable def lin {n : ℕ} (B : Fin n → Fin n → ℝ) (x : V n) : V n := fun i => ∑ j, B i j * x j
noncomputable def sys {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) (B : Fin n → Fin n → ℝ) (c x : V n) := quad A x x + lin B x + c
noncomputable def jac {n : ℕ} (A : Fin n → Fin n → Fin n → ℝ) (B : Fin n → Fin n → ℝ) (x u : V n) := quad A x u + quad A u x + lin B u
/-- The displayed family is the specialization with A i j k zero unless j = i, and c i = 1. The criterion tests boundedness of a ratio on the rank-at-most-one direction locus. -/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (A : Fin n → Fin n → Fin n → ℝ) (B : Fin n → Fin n → ℝ) (c : V n),
  (∀ x, sys A B c x = 0 → ∃ r : ℝ, 0 < r ∧ ∀ y, sys A B c y = 0 → ‖y - x‖ < r → y = x) ↔
  (∀ x, sys A B c x = 0 → ∃ M : ℝ, 0 < M ∧ ∀ u : V n, ‖u‖ = 1 →
    (∃ s : ℝ, s ≠ 0 ∧ jac A B x u = s • quad A u u) → jac A B x u ≠ 0 ∧ ‖quad A u u‖ ≤ M * ‖jac A B x u‖) := by sorry
end OMA.S_mo_477476
