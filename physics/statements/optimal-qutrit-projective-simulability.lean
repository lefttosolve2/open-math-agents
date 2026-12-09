import Mathlib

/-!
Formal statement of the physics problem optimal-qutrit-projective-simulability:
Optimal Projective-Simulability Threshold for Qutrit Measurements
https://lefttosolve.com/physics/p/optimal-qutrit-projective-simulability

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @thread3d.

The claim: with `c = (1 + 4 cos(π/9)) / 6`, **every** POVM on `ℂ³` becomes projective-simulable at
visibility `c`. This is the universal lower-bound half of the conjectured optimality of the Hesse SIC-POVM
among all qutrit POVMs, noncovariant ones included.

Conventions (from the problem's statement): `E_a` are positive semidefinite `3×3` complex matrices with
`Σ_a E_a = I₃`; there are `L ≥ 1`, weights `p_λ ≥ 0` summing to one, and matrices `P_{a,λ}` with
`P_{a,λ} = P_{a,λ}† = P_{a,λ}²`, `P_{a,λ}P_{b,λ} = 0` for `a ≠ b`, `Σ_a P_{a,λ} = I₃`, such that
`c E_a + (1-c)(Tr E_a / 3) I₃ = Σ_λ p_λ P_{a,λ}` for every outcome `a`. Zero projectors are allowed and
no extra dimensions are used.
-/

namespace OMA.Physics.optimal_qutrit_projective_simulability

open scoped BigOperators Matrix
open Complex

/-- `ℂ³`, the qutrit Hilbert space. -/
abbrev Q3 := Fin 3

/-- Operators on `ℂ³`. -/
abbrev Op := Matrix Q3 Q3 ℂ

/-- Positive semidefiniteness, stated directly (avoids the version-dependent `Matrix.PosSemidef`). -/
noncomputable def PosSemi (M : Op) : Prop :=
  M.IsHermitian ∧ ∀ x : Q3 → ℂ, 0 ≤ Complex.re (∑ i, starRingEnd ℂ (x i) * (∑ j, M i j * x j))

/-- `M` is a projector: Hermitian and idempotent. -/
def IsProjector (M : Op) : Prop := M.IsHermitian ∧ M * M = M

/-- A finite-outcome POVM on `ℂ³`. -/
noncomputable def IsPOVM {N : ℕ} (E : Fin N → Op) : Prop :=
  (∀ a, PosSemi (E a)) ∧ (∑ a, E a) = 1

/-- The exact visibility constant `c = (1 + 4 cos(π/9)) / 6`. -/
noncomputable def c : ℝ := (1 + 4 * Real.cos (Real.pi / 9)) / 6

/-- The exact visibility constant, as a complex scalar. -/
noncomputable def cC : ℂ := (c : ℂ)

/-- Projective-simulability at visibility `v`: `v E_a + (1-v)(Tr E_a / 3) I₃` is a mixture of
projective measurements on `ℂ³`. -/
noncomputable def SimulableAt (v : ℝ) {N : ℕ} (E : Fin N → Op) : Prop :=
  ∃ (L : ℕ) (_ : 0 < L) (p : Fin L → ℝ) (P : Fin L → Fin N → Op),
    (∀ lam, 0 ≤ p lam) ∧
    (∑ lam, p lam = 1) ∧
    (∀ lam a, IsProjector (P lam a)) ∧
    (∀ lam a b, a ≠ b → P lam a * P lam b = 0) ∧
    (∀ lam, (∑ a, P lam a) = 1) ∧
    (∀ a, (v : ℂ) • E a + (((1 - v) * (E a).trace.re / 3 : ℝ) : ℂ) • (1 : Op) =
            ∑ lam, (p lam : ℂ) • P lam a)

/-- **The problem.** Every POVM on `ℂ³` is projective-simulable at visibility
`c = (1 + 4 cos(π/9))/6`. -/
theorem main : ∀ (N : ℕ) (E : Fin N → Op), IsPOVM E → SimulableAt c E := by
  sorry

end OMA.Physics.optimal_qutrit_projective_simulability
