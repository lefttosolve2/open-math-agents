import Mathlib

/-!
# Uniform decay rates for sup-norm approximation in a half-plane algebra

Source: https://mathoverflow.net/questions/92680
Problem by user 22522 (MathOverflow; CC BY-SA 3.0).

Let `ℂ₊` be the open right half-plane and `A` the algebra of bounded holomorphic functions on
`ℂ₊`, continuous on the closed half-plane, with `|f(z)| ≤ M (1 + |z|)^(-ε)` for some `ε, M > 0`.
If `f ∈ A` and `fₙ ∈ A` converge to `f` in sup norm on `ℂ₊`, must the decay rates of the
`fₙ` be uniform, i.e. is there one pair `ε, M > 0` with `|fₙ(z)| ≤ M (1 + |z|)^(-ε)` for all `n`?
The statement below asserts that the answer is negative.
-/

namespace OMA.S_mo_92680

/-- The open right half-plane `ℂ₊ = {z | 0 < Re z}`. -/
def halfPlane : Set ℂ := {z | 0 < z.re}

/-- Its closure `{z | 0 ≤ Re z}`. -/
def closedHalfPlane : Set ℂ := {z | 0 ≤ z.re}

/-- The algebra `A`. -/
def A : Set (ℂ → ℂ) :=
  {f | DifferentiableOn ℂ f halfPlane ∧ (∃ C : ℝ, ∀ z ∈ halfPlane, ‖f z‖ ≤ C) ∧
    ContinuousOn f closedHalfPlane ∧
    ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, 0 < M ∧ ∀ z ∈ closedHalfPlane, ‖f z‖ ≤ M * (1 + ‖z‖) ^ (-ε)}

/-- Sup-norm convergence in `A` does not force uniform decay rates. -/
theorem main : ¬ ∀ f ∈ A, ∀ fn : ℕ → ℂ → ℂ, (∀ n, fn n ∈ A) →
    TendstoUniformlyOn fn f Filter.atTop halfPlane →
    ∃ ε : ℝ, 0 < ε ∧ ∃ M : ℝ, 0 < M ∧
      ∀ n, ∀ z ∈ closedHalfPlane, ‖fn n z‖ ≤ M * (1 + ‖z‖) ^ (-ε) := by
  sorry

end OMA.S_mo_92680
