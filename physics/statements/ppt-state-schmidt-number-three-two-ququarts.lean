import Mathlib

/-!
Formal statement of the physics problem ppt-state-schmidt-number-three-two-ququarts: Is there a PPT
state of two ququarts with Schmidt number three?
https://lefttosolve.com/physics/p/ppt-state-schmidt-number-three-two-ququarts

The Hilbert space is `ℂ⁴ ⊗ ℂ⁴`, represented on the product basis `Fin 4 × Fin 4`. Positive
semidefiniteness is written as Hermiticity and nonnegativity of the real quadratic form. The Schmidt
number condition uses finite convex combinations of rank-one projectors onto Euclidean-unit vectors.
-/

noncomputable section

namespace OMA.Physics.ppt_state_schmidt_number_three_two_ququarts

open Matrix

/-- The product basis of `ℂ⁴ ⊗ ℂ⁴`. -/
abbrev H : Type := Fin 4 × Fin 4

/-- Hermitian positive semidefiniteness of a complex matrix. -/
def PSD (ρ : Matrix H H ℂ) : Prop :=
  ρ.IsHermitian ∧ ∀ x : H → ℂ, 0 ≤ Complex.re (star x ⬝ᵥ (ρ *ᵥ x))

/-- The partial transpose on the second factor: `⟨ij|ρ^Γ|kl⟩ = ⟨il|ρ|kj⟩`. -/
def PT (ρ : Matrix H H ℂ) : Matrix H H ℂ :=
  fun i j => ρ (i.1, j.2) (j.1, i.2)

/-- A density matrix on `ℂ⁴ ⊗ ℂ⁴`. -/
def IsDensity (ρ : Matrix H H ℂ) : Prop := PSD ρ ∧ ρ.trace = 1

/-- A density matrix is PPT when its partial transpose is positive semidefinite. -/
def IsPPT (ρ : Matrix H H ℂ) : Prop := IsDensity ρ ∧ PSD (PT ρ)

/-- The coefficient matrix of a vector in the product basis. -/
def coeff (ψ : H → ℂ) : Matrix (Fin 4) (Fin 4) ℂ := fun i j => ψ (i, j)

/-- The Schmidt rank of a nonzero vector, given by the rank of its coefficient matrix. -/
noncomputable def schmidtRank (ψ : H → ℂ) : ℕ := (coeff ψ).rank

/-- The rank-one projector `|ψ⟩⟨ψ|`. -/
def projector (ψ : H → ℂ) : Matrix H H ℂ :=
  fun i j => ψ i * starRingEnd ℂ (ψ j)

/-- `SNLe k ρ` means that `ρ` is a finite convex combination of projectors onto unit vectors
whose Schmidt ranks are at most `k`. -/
def SNLe (k : ℕ) (ρ : Matrix H H ℂ) : Prop :=
  ∃ n : ℕ, ∃ p : Fin n → ℝ, ∃ ψ : Fin n → H → ℂ,
    (∀ m, 0 ≤ p m) ∧
      (∑ m, p m = 1) ∧
      (∀ m, ∑ i, Complex.normSq (ψ m i) = 1) ∧
      (∀ m, schmidtRank (ψ m) ≤ k) ∧
      ρ = ∑ m, (p m : ℂ) • projector (ψ m)

/-- The question: does a PPT density matrix on two ququarts have Schmidt number at least three? -/
theorem main : ∃ ρ : Matrix H H ℂ, IsPPT ρ ∧ ¬ SNLe 2 ρ := by
  sorry

end OMA.Physics.ppt_state_schmidt_number_three_two_ququarts
