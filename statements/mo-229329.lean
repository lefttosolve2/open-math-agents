import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Differentiating a Picard step in two different directions
Source: https://mathoverflow.net/questions/229329
See the distinction pointed out at https://mathoverflow.net/a/434163.

The matrix recursion with identity initial condition differentiates the
flow in its initial state. For a variation of the driver, the integrator
itself changes. We calculate both derivatives together in the scalar
case. The first step x + σ(x) W_t is exact, with w = W_t and h = H_t.
In particular its noise derivative is σ(x) H_t, even for constant σ.

For arbitrary depth the calculation is on every finite left-endpoint
grid. W and H then denote increments. The two inhomogeneous terms are
the initial perturbation v and the integral of σ against dH. This
answers the question about the meaning of D, without asserting a
limit theorem for the derivatives of approximations.
-/

namespace OMA.S_mo_229329

noncomputable def pic (σ : ℝ → ℝ) (x v : ℝ) (W H : ℕ → ℝ) (ε : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => x + ε * v
  | n+1, k => x + ε * v + ∑ j ∈ Finset.range k,
      σ (pic σ x v W H ε n j) * (W j + ε * H j)

noncomputable def tangent (σ : ℝ → ℝ) (x v : ℝ) (W H : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => v
  | n+1, k => v + ∑ j ∈ Finset.range k,
      (deriv σ (pic σ x v W H 0 n j) * tangent σ x v W H n j * W j +
        σ (pic σ x v W H 0 n j) * H j)

theorem main : ∀ (σ : ℝ → ℝ), Differentiable ℝ σ → ∀ x v : ℝ,
    (∀ w h : ℝ, HasDerivAt (fun ε => x + ε*v + σ (x + ε*v) * (w + ε*h))
      (v + (deriv σ x * v * w + σ x * h)) 0) ∧
    ∀ (W H : ℕ → ℝ) (n k : ℕ), HasDerivAt (fun ε => pic σ x v W H ε n k)
      (tangent σ x v W H n k) 0 := by
  sorry

end OMA.S_mo_229329
