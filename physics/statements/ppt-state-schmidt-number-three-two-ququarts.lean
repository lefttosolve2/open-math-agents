import Mathlib

/-!
Formal statement of the physics problem ppt-state-schmidt-number-three-two-ququarts:
Is there a PPT state of two ququarts with Schmidt number three?
https://lefttosolve.com/physics/p/ppt-state-schmidt-number-three-two-ququarts

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @thread3d.

The claim formalised here is the existence side: there **is** a PPT density matrix on
`ℂ⁴ ⊗ ℂ⁴` whose Schmidt number is at least three, i.e. one that is not a finite convex combination of
projectors onto unit vectors of Schmidt rank at most two. (Stating the existence claim is stating the
proposition under test; a proof settles it, a refutation is the negative answer.)

Conventions (from the problem's statement): `rho` is a positive semidefinite `16×16` complex matrix with
`tr rho = 1`; the partial transpose is `⟨ij| rho^Γ |kl⟩ = ⟨il| rho |kj⟩`; `rho` is PPT when `rho^Γ` is
positive semidefinite; the Schmidt rank of `psi = Σ_{i,j} c_{ij} e_i ⊗ e_j` is the rank of the matrix
`(c_{ij})`; the Schmidt number of `rho` is the least `k` such that `rho` is a finite convex combination of
projectors onto unit vectors of Schmidt rank at most `k`.
-/

namespace OMA.Physics.ppt_state_schmidt_number_three_two_ququarts

open scoped BigOperators Matrix
open Complex

/-- The single-ququart index. -/
abbrev D := Fin 4

/-- The joint index of `ℂ⁴ ⊗ ℂ⁴`. -/
abbrev J := D × D

/-- Operators on `ℂ⁴ ⊗ ℂ⁴`. -/
abbrev Op := Matrix J J ℂ

/-- Positive semidefiniteness, stated directly as a quadratic form. -/
noncomputable def PosSemi (M : Op) : Prop :=
  M.IsHermitian ∧ ∀ x : J → ℂ, 0 ≤ Complex.re (∑ i, starRingEnd ℂ (x i) * (∑ j, M i j * x j))

/-- `rho` is a density matrix: positive semidefinite and of trace one. -/
noncomputable def IsDensity (rho : Op) : Prop := PosSemi rho ∧ rho.trace = 1

/-- The partial transpose: `⟨ij| rho^Γ |kl⟩ = ⟨il| rho |kj⟩`. -/
noncomputable def partialTranspose (rho : Op) : Op :=
  fun i j => rho (i.1, j.2) (j.1, i.2)

/-- The coefficient matrix `(c_{ij})` of a vector `psi = Σ_{i,j} c_{ij} e_i ⊗ e_j`. -/
noncomputable def coeffMat (psi : J → ℂ) : Matrix D D ℂ := fun a b => psi (a, b)

/-- The Schmidt rank of `psi` is at most `k`. -/
noncomputable def SchmidtRankLE (k : ℕ) (psi : J → ℂ) : Prop := (coeffMat psi).rank ≤ k

/-- `psi` is a unit vector. -/
noncomputable def IsUnit (psi : J → ℂ) : Prop := ∑ x, Complex.normSq (psi x) = 1

/-- The rank-one projector `|psi⟩⟨psi|`. -/
noncomputable def proj (psi : J → ℂ) : Op := fun i j => psi i * starRingEnd ℂ (psi j)

/-- The Schmidt number of `rho` is at most `k`: `rho` is a finite convex combination of projectors onto
unit vectors of Schmidt rank at most `k`. -/
noncomputable def SchmidtNumberLE (k : ℕ) (rho : Op) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (psi : Fin n → J → ℂ),
    (∀ m, 0 ≤ w m) ∧
    (∑ m, w m = 1) ∧
    (∀ m, IsUnit (psi m) ∧ SchmidtRankLE k (psi m)) ∧
    rho = ∑ m, (w m : ℂ) • proj (psi m)

/-- **The problem.** There is a PPT density matrix on `ℂ⁴ ⊗ ℂ⁴` whose Schmidt number is not at most two. -/
theorem main :
    ∃ rho : Op, IsDensity rho ∧ PosSemi (partialTranspose rho) ∧ ¬ SchmidtNumberLE 2 rho := by
  sorry

end OMA.Physics.ppt_state_schmidt_number_three_two_ququarts
