import Mathlib

/-!
Formal statement of the physics problem ppt-state-schmidt-number-three-two-ququarts:
Is there a PPT state of two ququarts with Schmidt number three?
https://lefttosolve.com/physics/p/ppt-state-schmidt-number-three-two-ququarts

Let $H = \mathbb{C}^4 \otimes \mathbb{C}^4$. A density matrix on $H$ is a positive semidefinite
$16 \times 16$ complex matrix $\rho$ with $\operatorname{tr} \rho = 1$. Its partial transpose is
$\rho^{\Gamma} = (\mathrm{id} \otimes T)(\rho)$, i.e.
$\langle ij | \rho^{\Gamma} | kl \rangle = \langle il | \rho | kj \rangle$, and $\rho$ is PPT if
$\rho^{\Gamma}$ is positive semidefinite. The Schmidt rank of a nonzero vector
$\psi = \sum_{i,j} c_{ij}\, e_i \otimes e_j \in H$ is the rank of the $4 \times 4$ matrix
$(c_{ij})$. The Schmidt number of $\rho$ is the least $k$ such that $\rho$ is a finite convex
combination $\sum_m p_m |\psi_m\rangle\langle\psi_m|$ of projectors onto unit vectors $\psi_m$ of
Schmidt rank at most $k$.

Question: does there exist a PPT density matrix on $\mathbb{C}^4 \otimes \mathbb{C}^4$ with
Schmidt number at least 3, that is, one that is not a finite convex combination of projectors onto
unit vectors of Schmidt rank at most 2?

The body of `main` stays `sorry`: people review the statement word by word before any proof counts.
Written by @mrkengos.
-/

namespace OMA.Physics.ppt_state_schmidt_number_three_two_ququarts

open scoped ComplexOrder

/-- A density matrix on $\mathbb{C}^4 \otimes \mathbb{C}^4$ is a positive semidefinite
$16 \times 16$ complex matrix with trace $1$. -/
def IsDensityMatrix (ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose $(\mathrm{id} \otimes T)(\rho)$ on $\mathbb{C}^4 \otimes \mathbb{C}^4$,
defined entrywise by $\langle ij | \rho^{\Gamma} | kl \rangle = \langle il | \rho | kj \rangle$. -/
def partialTranspose (ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) :
    Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  fun a b => ρ (a.1, b.2) (b.1, a.2)

/-- A matrix $\rho$ on $\mathbb{C}^4 \otimes \mathbb{C}^4$ is PPT (positive partial transpose)
if its partial transpose $\rho^{\Gamma}$ is positive semidefinite. -/
def IsPPT (ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef

/-- The $4 \times 4$ coefficient matrix $(c_{ij})$ associated to a vector
$\psi = \sum_{i,j} c_{ij}\, e_i \otimes e_j \in \mathbb{C}^4 \otimes \mathbb{C}^4$. -/
def coeffMatrix (ψ : Fin 4 × Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => ψ (i, j)

/-- A vector $\psi \in \mathbb{C}^4 \otimes \mathbb{C}^4$ is a unit vector if
$\sum_{i,j} |\psi(i,j)|^2 = 1$. -/
def IsUnitVec (ψ : Fin 4 × Fin 4 → ℂ) : Prop :=
  (∑ x : Fin 4 × Fin 4, Complex.normSq (ψ x)) = 1

/-- The rank-one projector $|\psi\rangle\langle\psi|$ associated to $\psi$. -/
def pureStateProj (ψ : Fin 4 × Fin 4 → ℂ) : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ :=
  fun a b => ψ a * star (ψ b)

/-- A matrix $\rho$ has Schmidt number at most $2$ if it is a finite convex combination of
projectors onto unit vectors of Schmidt rank at most $2$. -/
def HasSchmidtNumberLeTwo (ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (ψ : Fin n → (Fin 4 × Fin 4 → ℂ)),
    (∀ m, 0 ≤ p m) ∧
    (∑ m, p m) = 1 ∧
    (∀ m, IsUnitVec (ψ m)) ∧
    (∀ m, (coeffMatrix (ψ m)).rank ≤ 2) ∧
    ρ = ∑ m, (p m : ℂ) • pureStateProj (ψ m)

/-- There exists a PPT density matrix on $\mathbb{C}^4 \otimes \mathbb{C}^4$ with Schmidt number
at least $3$ (i.e., not a finite convex combination of projectors onto unit vectors of Schmidt
rank at most $2$). -/
theorem main :
    ∃ ρ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ,
      IsDensityMatrix ρ ∧ IsPPT ρ ∧ ¬ HasSchmidtNumberLeTwo ρ := by
  sorry

end OMA.Physics.ppt_state_schmidt_number_three_two_ququarts
