import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Perfect Ququart Advantage with Two Measurement Settings

Formal statement for `physics/statements/two-input-perfect-ququart-advantage.lean`.
Problem: https://lefttosolve.com/physics/p/two-input-perfect-ququart-advantage
-/

open scoped BigOperators Matrix ComplexOrder

namespace OMA.Physics.two_input_perfect_ququart_advantage

/-- `4 × 4` complex matrix on `ℂ⁴`. -/
abbrev Mat4 : Type := Matrix (Fin 4) (Fin 4) ℂ

/-- A ququart density matrix on `ℂ⁴` is positive semidefinite with unit trace. -/
def IsQuquartDensity (ρ : Mat4) : Prop :=
  ρ.PosSemidef ∧ Matrix.trace ρ = 1

/-- A two-setting `nB`-outcome ququart POVM family `{M_{b|y}}_{b ∈ Fin nB, y ∈ Fin 2}` on `ℂ⁴`. -/
def IsTwoInputQuquartPOVM {nB : ℕ} (M : Fin 2 → Fin nB → Mat4) : Prop :=
  (∀ y : Fin 2, ∀ b : Fin nB, (M y b).PosSemidef) ∧
  (∀ y : Fin 2, (∑ b : Fin nB, M y b) = 1)

/-- A valid two-setting prepare-and-measure promise game on nonempty finite alphabets
`X = Fin nX` (`1 ≤ nX`) and `B = Fin nB` (`1 ≤ nB`): every promised input pair `(x, y) ∈ P`
has a nonempty winning output set `A x y ⊆ Fin nB`. -/
def IsValidTwoInputPromiseGame {nX nB : ℕ}
    (P : Set (Fin nX × Fin 2)) (A : Fin nX → Fin 2 → Set (Fin nB)) : Prop :=
  1 ≤ nX ∧ 1 ≤ nB ∧ ∀ x : Fin nX, ∀ y : Fin 2, (x, y) ∈ P → (A x y).Nonempty

/-- Existence of a perfect `4`-dimensional quantum strategy for `(P, A)`:
ququart density matrices `ρ_x` (`x ∈ Fin nX`) and a two-setting ququart POVM `M_{b|y}` such that
`Tr(ρ_x M_{b|y}) = 0` whenever `(x, y) ∈ P` and `b ∉ A x y`. -/
def HasPerfectQuquartQuantumStrategy {nX nB : ℕ}
    (P : Set (Fin nX × Fin 2)) (A : Fin nX → Fin 2 → Set (Fin nB)) : Prop :=
  ∃ (ρ : Fin nX → Mat4) (M : Fin 2 → Fin nB → Mat4),
    (∀ x : Fin nX, IsQuquartDensity (ρ x)) ∧
    IsTwoInputQuquartPOVM M ∧
    (∀ x : Fin nX, ∀ y : Fin 2, ∀ b : Fin nB,
      (x, y) ∈ P → b ∉ A x y → Matrix.trace (ρ x * M y b) = 0)

/-- Existence of a perfect `4`-message deterministic classical strategy for `(P, A)`:
an encoding `f : Fin nX → Fin 4` and a decoding `g : Fin 4 → Fin 2 → Fin nB` winning every
promised input pair `(x, y) ∈ P`. -/
def HasPerfectFourMessageClassicalStrategy {nX nB : ℕ}
    (P : Set (Fin nX × Fin 2)) (A : Fin nX → Fin 2 → Set (Fin nB)) : Prop :=
  ∃ (f : Fin nX → Fin 4) (g : Fin 4 → Fin 2 → Fin nB),
    ∀ x : Fin nX, ∀ y : Fin 2, (x, y) ∈ P → g (f x) y ∈ A x y

/-- Does there exist a valid two-setting prepare-and-measure promise game admitting a perfect
dimension-four quantum strategy but no perfect four-message classical strategy? -/
theorem main :
    ∃ (nX nB : ℕ) (P : Set (Fin nX × Fin 2)) (A : Fin nX → Fin 2 → Set (Fin nB)),
      IsValidTwoInputPromiseGame P A ∧
      HasPerfectQuquartQuantumStrategy P A ∧
      ¬ HasPerfectFourMessageClassicalStrategy P A := by
  sorry

end OMA.Physics.two_input_perfect_ququart_advantage
