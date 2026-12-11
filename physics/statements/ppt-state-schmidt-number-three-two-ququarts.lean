import Mathlib

/-!
Formal statement of the physics problem ppt-state-schmidt-number-three-two-ququarts: Is there a PPT
state of two ququarts with Schmidt number three?
https://lefttosolve.com/physics/p/ppt-state-schmidt-number-three-two-ququarts

The Hilbert space is `H = ℂ⁴ ⊗ ℂ⁴`, represented on the product basis `Fin 4 × Fin 4`.

* `PSD ρ` is Hermitian positive semidefiniteness (spelled out: Mathlib's `Matrix.PosSemidef` needs a
  `PartialOrder` on the scalars and `ℂ` has none).
* `PT ρ` is the partial transpose, `⟨i j|ρ^Γ|k l⟩ = ⟨i l|ρ|k j⟩`, i.e. `PT ρ (i,j) (k,l) = ρ (i,l) (k,j)`.
* `coeff ψ` is the `4 × 4` coefficient matrix `(i,j) ↦ ψ (i,j)` of the vector `ψ`, and
  `schmidtRank ψ = (coeff ψ).rank` is its Schmidt rank.
* `SNLe k ρ` says the Schmidt number of `ρ` is at most `k`: `ρ` is a finite convex combination
  `∑ m, p m • |ψ_m⟩⟨ψ_m|` with `p m ≥ 0`, `∑ p m = 1`, unit vectors `ψ_m`, and every `ψ_m` of
  Schmidt rank at most `k`.
* `main` asks the question: there is a PPT density matrix on `ℂ⁴ ⊗ ℂ⁴` (PSD, `trace ρ = 1`, `PT ρ`
  PSD) whose Schmidt number is at least three, i.e. `¬ SNLe 2 ρ`. A proof of `main` is the
  affirmative answer; a proof of `¬ main` is the negative one (every PPT state on two ququarts is a
  convex combination of projectors onto vectors of Schmidt rank at most 2).
-/

noncomputable section

namespace OMA.Physics.ppt_state_schmidt_number_three_two_ququarts

open Matrix

/-- The product basis of `ℂ⁴ ⊗ ℂ⁴`. -/
abbrev Idx : Type := Fin 4 × Fin 4

/-- Hermitian and positive semidefinite complex matrices. -/
def PSD (ρ : Matrix Idx Idx ℂ) : Prop :=
  ρ.IsHermitian ∧ ∀ x : Idx → ℂ, 0 ≤ Complex.re (star x ⬝ᵥ (ρ *ᵥ x))

/-- The partial transpose on the second factor, `⟨i j|ρ^Γ|k l⟩ = ⟨i l|ρ|k j⟩`. -/
def PT (ρ : Matrix Idx Idx ℂ) : Matrix Idx Idx ℂ :=
  fun i j => ρ (i.1, j.2) (j.1, i.2)

/-- The coefficient matrix `(i,j) ↦ ψ (i,j)` of a vector of `ℂ⁴ ⊗ ℂ⁴`. -/
def coeff (ψ : Idx → ℂ) : Matrix (Fin 4) (Fin 4) ℂ := fun i j => ψ (i, j)

/-- The Schmidt rank of a vector: the rank of its coefficient matrix. -/
def schmidtRank (ψ : Idx → ℂ) : ℕ := (coeff ψ).rank

/-- The Schmidt number of `ρ` is at most `k`: a finite convex combination of projectors onto unit
vectors of Schmidt rank at most `k`. -/
def SNLe (k : ℕ) (ρ : Matrix Idx Idx ℂ) : Prop :=
  ∃ n : ℕ, ∃ p : Fin n → ℝ, ∃ ψ : Fin n → Idx → ℂ,
    (∀ m, 0 ≤ p m) ∧ (∑ m, p m = 1) ∧
      (∀ m, ‖ψ m‖ = 1) ∧ (∀ m, schmidtRank (ψ m) ≤ k) ∧
      ρ = ∑ m, (p m : ℂ) • vecMulVec (ψ m) (star (ψ m))

/-- There is a PPT density matrix on two ququarts whose Schmidt number is at least three. -/
theorem main :
    ∃ ρ : Matrix Idx Idx ℂ, PSD ρ ∧ ρ.trace = 1 ∧ PSD (PT ρ) ∧ ¬ SNLe 2 ρ := by
  sorry

end OMA.Physics.ppt_state_schmidt_number_three_two_ququarts
