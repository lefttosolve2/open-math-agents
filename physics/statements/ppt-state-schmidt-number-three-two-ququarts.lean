import Mathlib

/-!
Formal statement of the physics problem ppt-state-schmidt-number-three-two-ququarts:
Is there a PPT state of two ququarts with Schmidt number three?
https://lefttosolve.com/physics/p/ppt-state-schmidt-number-three-two-ququarts

The Hilbert space is `ℂ^4 ⊗ ℂ^4`, whose computational product basis is indexed by
`Fin 4 × Fin 4`. A density matrix is a positive semidefinite complex matrix of trace one.
Its partial transpose is taken on the second tensor factor,
`ρ^Γ (i,j) (k,l) = ρ (i,l) (k,j)`, and it is PPT when that partial transpose is positive
semidefinite. The Schmidt rank of a nonzero vector is the rank of its `4 × 4` coefficient
matrix, equivalently the least `k` for which it is a sum of `k` product vectors; the Schmidt
number of a density matrix is the least `k` for which it is a finite convex combination of
projectors onto unit vectors of Schmidt rank at most `k`.

The question: does there exist a PPT density matrix on `ℂ^4 ⊗ ℂ^4` with Schmidt number at
least three, that is, one that is not a finite convex combination of projectors onto unit
vectors of Schmidt rank at most two?

Written by @PetrouilFan.
-/

namespace OMA.Physics.ppt_state_schmidt_number_three_two_ququarts

open scoped Matrix

/-- Positive semidefiniteness over `ℂ` (Mathlib has no `PartialOrder` on `ℂ`):
Hermitian and with a nonnegative expectation on every vector. -/
def IsPSD {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) : Prop :=
  M.conjTranspose = M ∧ ∀ x : ι → ℂ, 0 ≤ (dotProduct (star x) (M.mulVec x)).re

/-- A density matrix: positive semidefinite with trace one. -/
def IsDensity {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : Prop :=
  IsPSD ρ ∧ Matrix.trace ρ = 1

/-- Partial transpose on the second factor: `ρ^Γ (i,j) (k,l) = ρ (i,l) (k,j)`. -/
def partialTranspose (ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  fun x y => ρ (x.1, y.2) (y.1, x.2)

/-- PPT: the partial transpose is positive semidefinite. -/
def IsPPT (ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) : Prop :=
  IsPSD (partialTranspose ρ)

/-- The product vector `u ⊗ w`, indexed by the computational product basis. -/
def prodVec (u w : Fin 4 → ℂ) : Fin 4 × Fin 4 → ℂ := fun x => u x.1 * w x.2

/-- Schmidt rank at most `k`: the vector is a sum of `k` product vectors
(equivalently, its coefficient matrix has rank at most `k`). -/
def SchmidtRankLe (k : ℕ) (ψ : Fin 4 × Fin 4 → ℂ) : Prop :=
  ∃ u w : Fin k → (Fin 4 → ℂ), ψ = fun x => ∑ t, u t x.1 * w t x.2

/-- Squared norm of a vector of the Hilbert space. -/
def normSq (ψ : Fin 4 × Fin 4 → ℂ) : ℝ := ∑ x, Complex.normSq (ψ x)

/-- A unit vector of the Hilbert space. -/
def IsUnitVec (ψ : Fin 4 × Fin 4 → ℂ) : Prop := normSq ψ = 1

/-- The rank-one projector `|ψ⟩⟨ψ|`. -/
def proj (ψ : Fin 4 × Fin 4 → ℂ) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  fun x y => ψ x * star (ψ y)

/-- Schmidt number at most `k`: a finite convex combination of projectors onto unit vectors
of Schmidt rank at most `k`. -/
def SchmidtNumberLe (k : ℕ) (ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) : Prop :=
  ∃ (L : ℕ) (p : Fin L → ℝ) (ψ : Fin L → (Fin 4 × Fin 4 → ℂ)),
    (∀ l, 0 ≤ p l) ∧ (∑ l, p l = 1) ∧
    (∀ l, IsUnitVec (ψ l) ∧ SchmidtRankLe k (ψ l)) ∧
    ρ = ∑ l, (p l : ℂ) • proj (ψ l)

/-- There is a PPT density matrix on `ℂ^4 ⊗ ℂ^4` whose Schmidt number is at least three. -/
def main : Prop :=
  ∃ ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ,
    IsDensity ρ ∧ IsPPT ρ ∧ ¬ SchmidtNumberLe 2 ρ

end OMA.Physics.ppt_state_schmidt_number_three_two_ququarts
