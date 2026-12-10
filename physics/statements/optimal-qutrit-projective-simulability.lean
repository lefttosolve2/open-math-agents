import Mathlib

/-!
# Physics problem `optimal-qutrit-projective-simulability`

Optimal projective-simulability threshold for qutrit measurements.

https://lefttosolve.com/physics/p/optimal-qutrit-projective-simulability

Source: G. Cobucci, R. Brinster, S. Khandelwal, H. Kampermann, D. Bruss, N. Wyderka, A. Tavakoli,
Phys. Rev. Lett. 136, 060201 (2026), arXiv:2508.03652.

## The objects

* A POVM with `N >= 1` outcomes on `C^3` is a family `E : Fin N -> Matrix (Fin 3) (Fin 3) C` of
  positive semidefinite matrices with `sum a, E a = 1`.
* At visibility `v` its depolarized effects are `D_v(E)_a = v E_a + (1 - v) Tr(E_a)/3 * 1`. For a
  POVM effect `Tr(E_a)` is a real number, which is read here as the complex number
  `(E a).trace`.
* A POVM `M` is projective-simulable when it is a convex combination of projective POVMs:
  `M_a = sum j, p j * P j a` with weights `p j >= 0`, `sum j, p j = 1`, and, for each `j`, effects
  `P j a` that are hermitian idempotents (`P = P^dagger = P^2`) that annihilate each other
  (`P j a * P j b = 0` for `a != b`) and sum to the identity (`sum a, P j a = 1`). Zero projectors
  are allowed, all projectors act on `C^3` itself (no ancillary dimension), and no ordering of the
  outcomes is imposed.
* The visibility constant is `c = (1 + 4 cos (pi / 9)) / 6`.

## The statement

Cobucci et al. conjecture that the Hesse SIC-POVM is optimal among all qutrit POVMs: at visibility
`c` every qutrit POVM, covariant or not, becomes projective-simulable. That universal lower bound
is what `main` states, for every number of outcomes `N` and every POVM `E` on `C^3`.

The statement is the conjectured lower bound only: it does not assert optimality (that `c` cannot
be raised) and it is not restricted to Weyl-Heisenberg covariant measurements.
-/

namespace OMA.Physics.optimal_qutrit_projective_simulability

open Matrix

/-- A matrix on `C^3` is positive semidefinite when it is hermitian and `x^dagger A x` is a
nonnegative real number for every `x`. -/
def IsPSD (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  A.IsHermitian ∧ ∀ x : Fin 3 → ℂ, 0 ≤ (dotProduct (star x) (A.mulVec x)).re

/-- A POVM with `N` outcomes on `C^3`: positive semidefinite effects summing to the identity. -/
def IsPOVM (N : ℕ) (E : Fin N → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  (∀ a, IsPSD (E a)) ∧ ∑ a, E a = 1

/-- The visibility constant `c = (1 + 4 cos (pi / 9)) / 6`. -/
noncomputable def visibility : ℝ := (1 + 4 * Real.cos (Real.pi / 9)) / 6

/-- Depolarization at visibility `v`: `D_v(E)_a = v E_a + (1 - v) Tr(E_a) / 3 * 1`. -/
noncomputable def depolarize (v : ℝ) {N : ℕ} (E : Fin N → Matrix (Fin 3) (Fin 3) ℂ) :
    Fin N → Matrix (Fin 3) (Fin 3) ℂ :=
  fun a =>
    (v : ℂ) • E a + (((1 - v) / 3 : ℝ) : ℂ) • ((E a).trace • (1 : Matrix (Fin 3) (Fin 3) ℂ))

/-- Projective simulability of a finite-outcome POVM on `C^3`: a convex combination of
projective POVMs. Zero projectors are allowed. -/
def ProjectiveSimulable {N : ℕ} (M : Fin N → Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  ∃ (L : ℕ) (_ : 0 < L) (p : Fin L → ℝ) (P : Fin L → Fin N → Matrix (Fin 3) (Fin 3) ℂ),
    (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      (∀ j a, (P j a).IsHermitian) ∧ (∀ j a, P j a * P j a = P j a) ∧
      (∀ j a b, a ≠ b → P j a * P j b = 0) ∧ (∀ j, ∑ a, P j a = 1) ∧
      (∀ a, M a = ∑ j, (p j : ℂ) • P j a)

/-- Every qutrit POVM is projective-simulable at visibility `c = (1 + 4 cos (pi / 9)) / 6`. -/
theorem main :
    ∀ (N : ℕ), 0 < N → ∀ E : Fin N → Matrix (Fin 3) (Fin 3) ℂ,
      IsPOVM N E → ProjectiveSimulable (depolarize visibility E) := by
  sorry

end OMA.Physics.optimal_qutrit_projective_simulability
