import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Optimal Projective-Simulability Threshold for Qutrit Measurements

Formal statement for `physics/statements/optimal-qutrit-projective-simulability.lean`.
Problem: https://lefttosolve.com/physics/p/optimal-qutrit-projective-simulability
-/

open scoped BigOperators Matrix ComplexOrder

namespace OMA.Physics.optimal_qutrit_projective_simulability

/-- Complex `3 × 3` matrices acting on `ℂ³`. -/
abbrev QutritMat : Type := Matrix (Fin 3) (Fin 3) ℂ

/-- An `N`-outcome qutrit POVM: positive semidefinite `3 × 3` effects summing to `I₃`. -/
def IsQutritPOVM {N : ℕ} (E : Fin N → QutritMat) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ (∑ a, E a) = 1

/-- Exact conjectured visibility threshold `c = (1 + 4 cos(π / 9)) / 6`. -/
noncomputable def qutritVisibilityThreshold : ℝ :=
  (1 + 4 * Real.cos (Real.pi / 9)) / 6

/-- White-noise depolarized qutrit effect `c E_a + (1 - c) (Tr(E_a) / 3) I₃`. -/
noncomputable def depolarizedQutritEffect (c : ℝ) (Ea : QutritMat) : QutritMat :=
  (c : ℂ) • Ea + (((1 - c) : ℂ) * (Matrix.trace Ea / 3)) • (1 : QutritMat)

/-- An `N`-outcome projective measurement on `ℂ³` (zero projectors permitted). -/
def IsProjectiveMeasurement3 {N : ℕ} (P : Fin N → QutritMat) : Prop :=
  (∀ a, P a = (P a)ᴴ ∧ P a * P a = P a) ∧
  (∀ a b, a ≠ b → P a * P b = 0) ∧
  (∑ a, P a) = 1

/-- Projective simulability of an `N`-outcome measurement `M` on `ℂ³` without ancillas. -/
def IsProjectiveSimulable3 {N : ℕ} (M : Fin N → QutritMat) : Prop :=
  ∃ (L : ℕ), 1 ≤ L ∧
    ∃ (p : Fin L → ℝ) (P : Fin L → Fin N → QutritMat),
      (∀ l, 0 ≤ p l) ∧
      (∑ l, p l) = 1 ∧
      (∀ l, IsProjectiveMeasurement3 (P l)) ∧
      (∀ a, M a = ∑ l, (p l : ℂ) • P l a)

/-- Every finite-outcome qutrit POVM becomes projective-simulable at visibility
`c = (1 + 4 cos(π / 9)) / 6`. -/
theorem main :
    ∀ (N : ℕ), 1 ≤ N →
      ∀ (E : Fin N → QutritMat), IsQutritPOVM E →
        IsProjectiveSimulable3
          (fun a ↦ depolarizedQutritEffect qutritVisibilityThreshold (E a)) := by
  sorry

end OMA.Physics.optimal_qutrit_projective_simulability
