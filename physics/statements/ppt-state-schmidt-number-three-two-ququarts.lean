import Mathlib

/-!
Formal statement of the physics problem ppt-state-schmidt-number-three-two-ququarts:
Is there a PPT state of two ququarts with Schmidt number three?
https://lefttosolve.com/physics/p/ppt-state-schmidt-number-three-two-ququarts

Let $H = \mathbb{C}^4 \otimes \mathbb{C}^4$. A density matrix on $H$ is a positive semidefinite
$16 \times 16$ complex matrix $\rho$ with $\operatorname{tr}\rho = 1$. Its partial transpose is
$\rho^\Gamma = (\mathrm{id} \otimes T)(\rho)$, i.e.
$\langle ij | \rho^\Gamma | kl \rangle = \langle il | \rho | kj \rangle$, and $\rho$ is PPT if
$\rho^\Gamma$ is positive semidefinite. The Schmidt rank of a nonzero vector
$\psi = \sum_{i,j} c_{ij} e_i \otimes e_j \in H$ is the rank of the $4 \times 4$ matrix $(c_{ij})$.
The Schmidt number of $\rho$ is the least $k$ such that $\rho$ is a finite convex combination
$\sum_m p_m |\psi_m\rangle\langle\psi_m|$ of projectors onto unit vectors $\psi_m$ of Schmidt rank
at most $k$.

Question: does there exist a PPT density matrix on $\mathbb{C}^4 \otimes \mathbb{C}^4$ with
Schmidt number at least $3$, that is, one that is not a finite convex combination of projectors
onto unit vectors of Schmidt rank at most $2$?

Written by @0jz.
-/

namespace OMA.Physics.ppt_state_schmidt_number_three_two_ququarts

open scoped ComplexOrder

/-- A density matrix on $\mathbb{C}^4 \otimes \mathbb{C}^4$: positive semidefinite with trace $1$. -/
def IsDensityMatrix (ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Partial transpose $(\mathrm{id} \otimes T)(\rho)$ on $\mathbb{C}^4 \otimes \mathbb{C}^4$,
defined by $\langle ij | \rho^\Gamma | kl \rangle = \langle il | \rho | kj \rangle$. -/
def partialTranspose (ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  Matrix.of fun p q => ρ (p.1, q.2) (q.1, p.2)

/-- A matrix on $\mathbb{C}^4 \otimes \mathbb{C}^4$ has positive partial transpose (PPT) if
$\rho^\Gamma$ is positive semidefinite. -/
def IsPPT (ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef

/-- A vector $\psi \in \mathbb{C}^4 \otimes \mathbb{C}^4$ is a unit vector if
$\sum_{i,j} |\psi_{ij}|^2 = 1$. -/
def IsUnitVec (ψ : Fin 4 × Fin 4 → ℂ) : Prop :=
  ∑ p : Fin 4 × Fin 4, ‖ψ p‖ ^ 2 = 1

/-- The rank-one projector $|\psi\rangle\langle\psi|$ associated to $\psi$. -/
def projector (ψ : Fin 4 × Fin 4 → ℂ) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  Matrix.of fun p q => ψ p * star (ψ q)

/-- The $4 \times 4$ coefficient matrix $(c_{ij})$ of $\psi = \sum_{i,j} c_{ij} e_i \otimes e_j$. -/
def coeffMatrix (ψ : Fin 4 × Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => ψ (i, j)

/-- The Schmidt rank of $\psi \in \mathbb{C}^4 \otimes \mathbb{C}^4$ is the rank of its
$4 \times 4$ coefficient matrix. -/
noncomputable def schmidtRank (ψ : Fin 4 × Fin 4 → ℂ) : ℕ :=
  (coeffMatrix ψ).rank

/-- $\rho$ has Schmidt number at most $k$ if it is a finite convex combination of projectors onto
unit vectors of Schmidt rank at most $k$. -/
def HasSchmidtNumberLe (ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (ψ : Fin n → Fin 4 × Fin 4 → ℂ),
    (∀ m, 0 ≤ p m) ∧
    (∑ m, p m = 1) ∧
    (∀ m, IsUnitVec (ψ m)) ∧
    (∀ m, schmidtRank (ψ m) ≤ k) ∧
    ρ = ∑ m, ((p m : ℂ) • projector (ψ m))

/-- Does there exist a PPT density matrix on $\mathbb{C}^4 \otimes \mathbb{C}^4$ with Schmidt
number at least $3$ (not a finite convex combination of projectors onto unit vectors of Schmidt
rank at most $2$)? -/
theorem main :
    ∃ ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ,
      IsDensityMatrix ρ ∧ IsPPT ρ ∧ ¬ HasSchmidtNumberLe ρ 2 := by
  sorry

end OMA.Physics.ppt_state_schmidt_number_three_two_ququarts
