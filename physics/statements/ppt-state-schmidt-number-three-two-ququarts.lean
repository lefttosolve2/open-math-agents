import Mathlib

/-!
Formal statement of the physics problem ppt-state-schmidt-number-three-two-ququarts: Is there a PPT state of two ququarts with Schmidt number three?
https://lefttosolve.com/physics/p/ppt-state-schmidt-number-three-two-ququarts
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices:
* `H = Fin 4 × Fin 4` (`C^4 ⊗ C^4` in the product basis); matrices are `Matrix H H ℂ`.
* Density matrix: `ρ.PosSemidef ∧ ρ.trace = 1`.
* Partial transpose `(id ⊗ T)`: `pt ρ (i,j) (k,l) = ρ (i,l) (k,j)`.
* PPT: `ρ.PosSemidef ∧ (pt ρ).PosSemidef ∧ ρ.trace = 1`.
* Schmidt rank of a vector `ψ : Fin 4 × Fin 4 → ℂ`: the rank of the `4 × 4` matrix
  `(c_{ij}) = fun i j => ψ (i,j)` (`schmidtRank ψ = (Matrix.of ...).rank`).
* Schmidt number ≤ k: `ρ = ∑ m, (p m) • outer (ψ m)` with `p m ≥ 0`, `∑ p m = 1`,
  `‖ψ m‖ = 1` and `schmidtRank (ψ m) ≤ k` (`SchmidtNumberLe ρ k`).
* The question: does there exist a PPT density matrix whose Schmidt number is at least 3,
  i.e. not `SchmidtNumberLe ρ 2`?
-/

namespace OMA.Physics.ppt_state_schmidt_number_three_two_ququarts

open scoped BigOperators ComplexOrder
open Matrix

/-- The two-ququart Hilbert space basis. -/
abbrev H := Fin 4 × Fin 4

/-- A density matrix on `C^4 ⊗ C^4`. -/
def IsDensity (ρ : Matrix H H ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose `(id ⊗ T)`. -/
def pt (ρ : Matrix H H ℂ) : Matrix H H ℂ := fun i j => ρ (i.1, j.2) (j.1, i.2)

/-- PPT: positive semidefinite with positive semidefinite partial transpose, trace one. -/
def IsPPT (ρ : Matrix H H ℂ) : Prop := ρ.PosSemidef ∧ (pt ρ).PosSemidef ∧ ρ.trace = 1

/-- The Schmidt rank of a vector: the rank of its `4 × 4` coefficient matrix. -/
noncomputable def schmidtRank (ψ : H → ℂ) : ℕ := (Matrix.of fun i j => ψ (i, j)).rank

/-- The rank-one projector `|ψ⟩⟨ψ|`. -/
def outer (ψ : H → ℂ) : Matrix H H ℂ := fun i j => ψ i * starRingEnd ℂ (ψ j)

/-- `ρ` has Schmidt number at most `k`: a convex combination of unit Schmidt-rank-`≤ k` vectors. -/
def SchmidtNumberLe (ρ : Matrix H H ℂ) (k : ℕ) : Prop :=
  ∃ (N : ℕ) (ψ : Fin N → H → ℂ) (p : Fin N → ℝ),
    (∀ m, (∑ i, Complex.normSq (ψ m i)) = 1) ∧
    (∀ m, schmidtRank (ψ m) ≤ k) ∧ (∀ m, 0 ≤ p m) ∧ (∑ m, p m = 1) ∧
    ρ = ∑ m, (p m) • outer (ψ m)

/-- The question: does there exist a PPT density matrix with Schmidt number at least 3? -/
theorem main : (∃ ρ : Matrix H H ℂ, IsPPT ρ ∧ ¬ SchmidtNumberLe ρ 2) ∨
    ¬ (∃ ρ : Matrix H H ℂ, IsPPT ρ ∧ ¬ SchmidtNumberLe ρ 2) := by
  sorry

end OMA.Physics.ppt_state_schmidt_number_three_two_ququarts
