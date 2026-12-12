import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order

/-!
# An implementable upper bound for balanced truncation
Source: https://mathoverflow.net/questions/177441
Energy method as in Sandberg and Rantzer,
https://lucris.lub.lu.se/ws/portalfiles/portal/4812893/625601.pdf

For stable continuous-time linear systems use balanced coordinates.
Group equal discarded Hankel singular values into blocks. Given rational
upper enclosures s i for the successive block values, add them and double
the sum. We prove that this rational computation bounds the output error
per unit input energy norm under the following signal-space hypotheses.
Computing the balanced realization and enclosing its spectrum are separate.

X, U and Y may be the real L² spaces of state, input and output signals
on one finite time horizon. Use a common state dimension by zero padding.
At one stage x and r are the full and padded reduced trajectories, dx
and dr their time derivatives. The residual v lies in the deleted block.
P and Q are the balanced Gramian and its inverse, Z is B*Q. The two
quadratic inequalities are the observability and controllability Lyapunov
inequalities integrated on signals. The last two signs are endpoint
conditions: for zero initial data integration by parts gives one half of
a nonnegative final quadratic energy. A common feedthrough cancels.
-/

open scoped InnerProductSpace

namespace OMA.S_mo_177441

def bound (k : ℕ) (s : ℕ → ℚ) : ℚ := 2 * ∑ i ∈ Finset.range k, s i

variable {U X Y : Type}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def block (u : U) (err : Y) (σ : ℝ)
    (A P Q : X →ₗ[ℝ] X) (B : U →ₗ[ℝ] X) (C : X →ₗ[ℝ] Y) (Z : X →ₗ[ℝ] U) : Prop :=
  (∀ w, 2 * ⟪P w, A w⟫_ℝ + ‖C w‖^2 ≤ 0) ∧
  (∀ w, 2 * ⟪Q w, A w⟫_ℝ + ‖Z w‖^2 ≤ 0) ∧
  (∀ w, ⟪Q w, B u⟫_ℝ = ⟪Z w, u⟫_ℝ) ∧
  ∃ x r dx dr v : X, dx = A x + B u ∧ dr = A r + B u - v ∧
    err = C (x-r) ∧ ⟪r,v⟫_ℝ = 0 ∧
    (∀ w, ⟪P w, v⟫_ℝ = σ * ⟪w,v⟫_ℝ) ∧
    (∀ w, σ * ⟪Q w, v⟫_ℝ = ⟪w,v⟫_ℝ) ∧
    0 ≤ ⟪P (x-r), dx-dr⟫_ℝ ∧ 0 ≤ ⟪Q (x+r), dx+dr⟫_ℝ

theorem main : ∀ (k : ℕ) (s : ℕ → ℚ) (σ : ℕ → ℝ) (u : U) (y : ℕ → Y)
    (A P Q : ℕ → X →ₗ[ℝ] X) (B : ℕ → U →ₗ[ℝ] X)
    (C : ℕ → X →ₗ[ℝ] Y) (Z : ℕ → X →ₗ[ℝ] U),
    (∀ i < k, 0 < σ i ∧ σ i ≤ (s i : ℝ) ∧
      block u (y i - y (i+1)) (σ i) (A i) (P i) (Q i) (B i) (C i) (Z i)) →
    ‖y 0 - y k‖ ≤ (bound k s : ℝ) * ‖u‖ := by
  sorry

end OMA.S_mo_177441
