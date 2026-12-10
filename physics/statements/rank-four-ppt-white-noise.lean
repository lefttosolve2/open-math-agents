import Mathlib

/-!
# White-noise robustness of rank-four three-qubit PPT states

Let `H = (ℂ²)^{⊗3}`, indexed by the computational product basis `{0,1}^3`.  For a matrix `ρ` on
`H` and `r ∈ {1,2,3}`, the partial transpose on qubit `r` is

`ρ^Γ_r(i,j) = ρ(i[r ← j_r], j[r ← i_r])`.

A density matrix is PPT across all three cuts if `ρ` and each `ρ^Γ_r` are Hermitian positive
semidefinite and `Tr ρ = 1`.

A matrix is fully separable if it is a finite convex combination of projectors
`|a ⊗ b ⊗ c⟩⟨a ⊗ b ⊗ c|` with `a, b, c ∈ ℂ²` unit vectors.  Mixing in white noise gives
`(1-λ) ρ + λ I₈/8`; the least such `λ` yielding a fully separable state is the white-noise
threshold.

The question is whether, for every PPT density matrix `ρ` of rank exactly four,
`(1-λ₀) ρ + λ₀ I₈/8` is fully separable at `λ₀ = 1 - 1/√2`.
-/

namespace OMA.Physics.rank_four_ppt_white_noise

open Finset

/-- The three-qubit Hilbert space `H = (ℂ²)^{⊗3}`, indexed by bit strings. -/
abbrev H3 := Fin 3 → Fin 2

/-- Positive semidefiniteness for complex matrices: Hermitian and nonnegative on every vector. -/
def IsPSD {ι : Type} [Fintype ι] (M : Matrix ι ι ℂ) : Prop :=
  M.conjTranspose = M ∧ ∀ x : ι → ℂ, 0 ≤ (dotProduct (star x) (M.mulVec x)).re

/-- Partial transpose of a three-qubit matrix on the qubit `r`. -/
def partialTranspose (r : Fin 3) (ρ : Matrix H3 H3 ℂ) : Matrix H3 H3 ℂ :=
  fun i j => ρ (fun k => if k = r then j r else i k) (fun k => if k = r then i r else j k)

/-- A density matrix that is PPT across all three cuts: `ρ` and every `ρ^Γ_r` are Hermitian
positive semidefinite, and `Tr ρ = 1`. -/
def IsPPT3 (ρ : Matrix H3 H3 ℂ) : Prop :=
  IsPSD ρ ∧ (∀ r : Fin 3, IsPSD (partialTranspose r ρ)) ∧ Matrix.trace ρ = 1

/-- A unit vector of `ℂ²`. -/
def IsUnitVec (v : Fin 2 → ℂ) : Prop := ∑ i, Complex.normSq (v i) = 1

/-- The projector onto the product vector `a ⊗ b ⊗ c`. -/
def productProjector (a b c : Fin 2 → ℂ) : Matrix H3 H3 ℂ :=
  fun i j => (a (i 0) * b (i 1) * c (i 2)) * star (a (j 0) * b (j 1) * c (j 2))

/-- Full separability: a finite convex combination of projectors onto product vectors. -/
def FullySeparable (ρ : Matrix H3 H3 ℂ) : Prop :=
  ∃ (L : ℕ) (p : Fin L → ℝ) (a b c : Fin L → Fin 2 → ℂ),
    (∀ l, 0 ≤ p l) ∧ (∑ l, p l = 1) ∧
    (∀ l, IsUnitVec (a l) ∧ IsUnitVec (b l) ∧ IsUnitVec (c l)) ∧
    ρ = ∑ l, (p l : ℂ) • productProjector (a l) (b l) (c l)

/-- The GHZ-diagonal white-noise threshold `λ₀ = 1 - 1/√2`. -/
noncomputable def lambda0 : ℝ := 1 - 1 / Real.sqrt 2

/-- At `λ₀ = 1 - 1/√2`, every rank-four PPT three-qubit density matrix becomes separable after
mixing with white noise. -/
def main : Prop :=
  ∀ ρ : Matrix H3 H3 ℂ, IsPPT3 ρ → Matrix.rank ρ = 4 →
    FullySeparable ((1 - (lambda0 : ℂ)) • ρ + (lambda0 : ℂ) • ((1 / 8 : ℂ) • 1))

end OMA.Physics.rank_four_ppt_white_noise
