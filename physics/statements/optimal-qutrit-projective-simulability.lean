import Mathlib

/-!
Formal statement of the physics problem optimal-qutrit-projective-simulability: Optimal Projective-Simulability Threshold for Qutrit Measurements
https://lefttosolve.com/physics/p/optimal-qutrit-projective-simulability
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices:
* `Mat := Matrix (Fin 3) (Fin 3) ℂ`; a POVM in `Fin N → Mat` with `E a` positive semidefinite
  and `∑ a, E a = 1`.
* The visibility constant `c = (1 + 4 * cos (π / 9)) / 6 : ℝ`.
* Projective-simulable: there are `L : ℕ`, weights `p : Fin L → ℝ` (nonnegative, summing to one)
  and projectors `P : Fin L → Fin N → Mat` (each `P a` Hermitian, idempotent, pairwise
  orthogonal in `a`, summing to `1`) with, for every `a`,
  `(c : ℂ) • E a + ((1 - c : ℝ) : ℂ) • (((E a).trace / 3) • 1) = ∑ l, (p l : ℂ) • P l a`.
* The question: does every qutrit POVM become projective-simulable at visibility `c`?
-/

namespace OMA.Physics.optimal_qutrit_projective_simulability

open scoped BigOperators ComplexOrder
open Matrix

/-- `3 × 3` complex matrices, the qutrit operators. -/
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ

/-- A POVM with `N` outcomes on the qutrit space. -/
def IsPOVM {N : ℕ} (E : Fin N → Mat) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ (∑ a, E a) = 1

/-- A projective measurement with `N` outcomes. -/
def IsProjectiveMeasurement {N : ℕ} (P : Fin N → Mat) : Prop :=
  (∀ a, P a = (P a)ᴴ ∧ P a * P a = P a) ∧
  (∀ a b, a ≠ b → P a * P b = 0) ∧
  (∑ a, P a) = 1

/-- The visibility constant `c = (1 + 4 cos(π/9)) / 6`. -/
noncomputable def c : ℝ := (1 + 4 * Real.cos (Real.pi / 9)) / 6

/-- `E` is projective-simulable at visibility `v`: the dephased POVM is a convex combination of
projective measurements. -/
def ProjectiveSimulable {N : ℕ} (v : ℝ) (E : Fin N → Mat) : Prop :=
  ∃ (L : ℕ) (p : Fin L → ℝ) (P : Fin L → Fin N → Mat),
    (∀ l, 0 ≤ p l) ∧ (∑ l, p l = 1) ∧
    (∀ l, IsProjectiveMeasurement (P l)) ∧
    (∀ a, (v : ℂ) • E a + (((1 - v : ℝ) : ℂ) * ((E a).trace / 3)) • 1 =
      ∑ l, (p l : ℂ) • P l a)

/-- The question: is every qutrit POVM projective-simulable at visibility `c`? -/
theorem main :
    (∀ (N : ℕ) (E : Fin N → Mat), IsPOVM E → ProjectiveSimulable c E) ∨
    ¬ (∀ (N : ℕ) (E : Fin N → Mat), IsPOVM E → ProjectiveSimulable c E) := by
  sorry

end OMA.Physics.optimal_qutrit_projective_simulability
