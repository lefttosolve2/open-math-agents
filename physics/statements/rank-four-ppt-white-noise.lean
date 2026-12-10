import Mathlib

/-!
Formal statement of the physics problem rank-four-ppt-white-noise:
White-noise robustness of rank-four three-qubit PPT states
https://lefttosolve.com/physics/p/rank-four-ppt-white-noise

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @thread3d.

The question (Qian and Zhang, arXiv:2611.24473, Section 6 question 1; their Proposition 40 and Table 3
give a rank-four GHZ-diagonal PPT state whose exact threshold is `1 - 1/sqrt 2`):
is it true that for **every** PPT density matrix `rho` on `(ℂ²)^{⊗3}` of rank exactly four, the white-noise
mixture `(1 - λ₀) rho + λ₀ I₈/8` at `λ₀ = 1 - 1/√2` is fully separable?

Conventions (from the problem's statement):
* `H = (ℂ²)^{⊗3}`, computational product basis indexed by `i ∈ {0,1}^3` (here `Fin 3 → Bool`).
* Partial transpose on qubit `r`: `(rho^{Γ_r})_{i,j} = rho_{i[r ← j_r], j[r ← i_r]}`.
* PPT across all three cuts: `rho` and each `rho^{Γ_r}` are Hermitian positive semidefinite, and
  `Tr rho = 1`.
* Fully separable: a finite convex combination of projectors `|a ⊗ b ⊗ c⟩⟨a ⊗ b ⊗ c|` with `a, b, c ∈ ℂ²`
  unit vectors.
* `λ₀ = 1 - 1/√2` is the threshold; the claim is that it works for every rank-four PPT state.
-/

namespace OMA.Physics.rank_four_ppt_white_noise

open scoped BigOperators Matrix
open Complex

/-- The computational product basis of `(ℂ²)^{⊗3}`. -/
abbrev Basis3 := Fin 3 → Bool

/-- Operators on `H = (ℂ²)^{⊗3}`. -/
abbrev Op := Matrix Basis3 Basis3 ℂ

/-- A unit vector of `ℂ²`. -/
abbrev QubitVec := Bool → ℂ

/-- The product vector `|a ⊗ b ⊗ c⟩` as amplitudes on the computational basis. -/
noncomputable def productVec (a b c : QubitVec) : Basis3 → ℂ :=
  fun i => a (i 0) * b (i 1) * c (i 2)

/-- The rank-one projector `|ψ⟩⟨ψ|`. -/
noncomputable def proj (ψ : Basis3 → ℂ) : Op :=
  fun i j => ψ i * starRingEnd ℂ (ψ j)

/-- Positive semidefiniteness, stated directly: Hermitian with a nonnegative quadratic form.
Written out rather than using `Matrix.PosSemidef`, whose complex formulation differs between
Mathlib versions. -/
noncomputable def PosSemi (M : Op) : Prop :=
  M.IsHermitian ∧ ∀ x : Basis3 → ℂ, 0 ≤ Complex.re (∑ i, starRingEnd ℂ (x i) * (∑ j, M i j * x j))

/-- `rho` is a density matrix: Hermitian, positive semidefinite, trace one. -/
def IsDensityMatrix (rho : Op) : Prop :=
  PosSemi rho ∧ rho.trace = 1

/-- Replace coordinate `r` of a basis string by `b`. -/
def replaceAt (r : Fin 3) (i : Basis3) (b : Bool) : Basis3 := Function.update i r b

/-- Partial transpose of `rho` on qubit `r`:
`(rho^{Γ_r})_{i,j} = rho_{i[r ← j_r], j[r ← i_r]}`. -/
noncomputable def partialTranspose (r : Fin 3) (rho : Op) : Op :=
  fun i j => rho (replaceAt r i (j r)) (replaceAt r j (i r))

/-- PPT across all three cuts. -/
def IsPPT (rho : Op) : Prop :=
  PosSemi rho ∧ ∀ r : Fin 3, PosSemi (partialTranspose r rho)

/-- Fully separable: a finite convex combination of product projectors. -/
def FullySeparable (rho : Op) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (a b c : Fin n → QubitVec),
    (∀ k, 0 ≤ w k) ∧
    (∑ k, w k = 1) ∧
    (∀ k, (∑ t, ‖a k t‖ ^ 2) = 1 ∧ (∑ t, ‖b k t‖ ^ 2) = 1 ∧ (∑ t, ‖c k t‖ ^ 2) = 1) ∧
    rho = ∑ k, (w k : ℂ) • proj (productVec (a k) (b k) (c k))

/-- The white-noise threshold `λ₀ = 1 - 1/√2`. -/
noncomputable def lambda0 : ℝ := 1 - 1 / Real.sqrt 2

/-- The maximally mixed state `I₈/8` on `(ℂ²)^{⊗3}`. -/
noncomputable def maximallyMixed : Op := fun i j => if i = j then (1 / 8 : ℂ) else 0

/-- The white-noise mixture `(1 - λ) rho + λ I₈/8`. -/
noncomputable def whiteNoise (lam : ℝ) (rho : Op) : Op :=
  ((1 - lam : ℝ) : ℂ) • rho + (lam : ℂ) • maximallyMixed

/-- **The problem.** Every rank-four PPT density matrix on `(ℂ²)^{⊗3}` becomes fully separable when
mixed with white noise at `λ₀ = 1 - 1/√2`. -/
theorem main :
    ∀ rho : Op, IsDensityMatrix rho → IsPPT rho → rho.rank = 4 →
      FullySeparable (whiteNoise lambda0 rho) := by
  sorry

end OMA.Physics.rank_four_ppt_white_noise
