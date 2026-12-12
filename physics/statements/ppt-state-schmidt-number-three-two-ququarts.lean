import Mathlib

/-!
# Is there a PPT state of two ququarts with Schmidt number three?

Source: https://lefttosolve.com/physics/p/ppt-state-schmidt-number-three-two-ququarts
Credit: @OceanCoombs

Let $H = \mathbb{C}^4 \otimes \mathbb{C}^4$, indexed by `Fin 4 × Fin 4`.
A density matrix on $H$ is a positive semidefinite $16 \times 16$ complex matrix $\rho$
with $\operatorname{tr}\rho = 1$.

Its partial transpose is $\rho^{\Gamma} = (\mathrm{id} \otimes T)(\rho)$, i.e.
$\langle ij | \rho^{\Gamma} | kl \rangle = \langle il | \rho | kj \rangle$,
and $\rho$ is PPT if $\rho^{\Gamma}$ is positive semidefinite.

The Schmidt rank of a vector $\psi = \sum_{i,j} c_{ij} e_i \otimes e_j \in H$ is the rank
of the $4 \times 4$ coefficient matrix $(c_{ij})$.

The Schmidt number of $\rho$ is the least $k$ such that $\rho$ is a finite convex combination
$\sum_m p_m |\psi_m\rangle\langle\psi_m|$ of projectors onto vectors $\psi_m$ of Schmidt rank
at most $k$.

Question: does there exist a PPT density matrix on $\mathbb{C}^4 \otimes \mathbb{C}^4$ with
Schmidt number at least 3, that is, one that is not a finite convex combination of projectors
onto vectors of Schmidt rank at most 2?
-/

namespace OMA.Physics.ppt_state_schmidt_number_three_two_ququarts

open scoped BigOperators ComplexOrder Matrix

abbrev QuquartState := Fin 4 × Fin 4 → ℂ
abbrev QuquartOperator := Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ

/-- A density matrix is a positive semidefinite $16 \times 16$ complex matrix with trace 1. -/
def IsDensityMatrix (ρ : QuquartOperator) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose $\rho^{\Gamma} = (\mathrm{id} \otimes T)(\rho)$. -/
def partialTranspose (ρ : QuquartOperator) : QuquartOperator :=
  fun (i, j) (k, l) => ρ (i, l) (k, j)

/-- A density matrix $\rho$ is PPT (positive partial transpose) if $\rho^{\Gamma}$ is positive semidefinite. -/
def IsPPT (ρ : QuquartOperator) : Prop :=
  IsDensityMatrix ρ ∧ (partialTranspose ρ).PosSemidef

/-- The $4 \times 4$ coefficient matrix $(c_{ij})$ of a vector $\psi \in \mathbb{C}^4 \otimes \mathbb{C}^4$. -/
def coeffMatrix (ψ : QuquartState) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun i j => ψ (i, j)

/-- A vector $\psi$ has Schmidt rank at most 2 if its coefficient matrix has rank $\le 2$. -/
def HasSchmidtRankAtMostTwo (ψ : QuquartState) : Prop :=
  (coeffMatrix ψ).rank ≤ 2

/-- The rank-one operator $|\psi\rangle\langle\psi|$. -/
def projector (ψ : QuquartState) : QuquartOperator :=
  fun (i, j) (k, l) => ψ (i, j) * star (ψ (k, l))

/-- A density matrix $\rho$ has Schmidt number at most 2 if it is a finite convex combination
of projectors onto vectors of Schmidt rank at most 2. -/
def HasSchmidtNumberAtMostTwo (ρ : QuquartOperator) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (ψ : ι → QuquartState),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ (∀ i, HasSchmidtRankAtMostTwo (ψ i)) ∧
      ρ = ∑ i, (p i : ℂ) • projector (ψ i)

/-- Main statement: existence of a PPT density matrix on $\mathbb{C}^4 \otimes \mathbb{C}^4$
with Schmidt number at least 3 (i.e., not of Schmidt number at most 2). -/
theorem main : ∃ ρ : QuquartOperator, IsPPT ρ ∧ ¬ HasSchmidtNumberAtMostTwo ρ := by
  sorry

end OMA.Physics.ppt_state_schmidt_number_three_two_ququarts
