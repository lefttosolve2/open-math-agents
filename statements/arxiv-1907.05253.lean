import Mathlib

open scoped BigOperators

/-!
# Curvature cancellation in integration by parts on level sets

Xavier Cabré, *A new proof of the boundedness results for stable solutions to semilinear
elliptic equations*, pointwise identity converting (2.5) into the mean-curvature term.
https://arxiv.org/abs/1907.05253

At a regular point, let g and U be the gradient and Hessian of u. The ν, r and D
below are the unit normal, the derivatives of the gradient length, and the derivatives
of the normal given by (2.7). The identity is the coefficient of the test
function in the interior term of the proof of Lemma 2.1.
-/

namespace OMA.S_arxiv_1907_05253

theorem main : ∀ (n : ℕ) (g : Fin n → ℝ) (U : Fin n → Fin n → ℝ)
    (_hsym : ∀ i j, U i j = U j i) (_hg : ∑ j, g j ^ 2 ≠ 0) (i : Fin n),
    let s := Real.sqrt (∑ j, g j ^ 2)
    let ν := fun j => g j / s
    let r := fun j => ∑ k, U k j * ν k
    let D := fun j k => (U j k - r k * ν j) / s
    r i - (∑ k, (r k * ν k * ν i + s * (D k k * ν i + ν k * D i k))) =
      -(s * (∑ k, D k k) * ν i) := by
  sorry

end OMA.S_arxiv_1907_05253
