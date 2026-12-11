import Mathlib

/-!
# Measurable maximizing index for truncated Fourier sums

MathOverflow 229415, question 1 and the answer by user85801.
https://mathoverflow.net/a/231603

Among the first M symmetric Fourier partial sums on the circle, the least
index at which the maximum modulus is attained is a measurable function.
-/

namespace OMA.S_mo_229415

noncomputable def partialSum (a : ℤ → ℂ) (N : ℕ) (x : AddCircle (2 * Real.pi)) : ℂ :=
  ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), a k * fourier k x

theorem main : ∀ (a : ℤ → ℂ) (M : ℕ), 1 ≤ M →
    ∃ n : AddCircle (2 * Real.pi) → ℕ, Measurable n ∧
      ∀ x, 1 ≤ n x ∧ n x ≤ M ∧
        (∀ j, 1 ≤ j → j ≤ M → ‖partialSum a j x‖ ≤ ‖partialSum a (n x) x‖) ∧
        (∀ j, 1 ≤ j → j < n x → ‖partialSum a j x‖ < ‖partialSum a (n x) x‖) := by
  sorry

end OMA.S_mo_229415
