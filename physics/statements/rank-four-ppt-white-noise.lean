import Mathlib

/-!
Formal statement of the physics problem rank-four-ppt-white-noise: White-noise robustness of
rank-four three-qubit PPT states. https://lefttosolve.com/physics/p/rank-four-ppt-white-noise

The Hilbert space is `H = (ℂ²)⊗(ℂ²)⊗(ℂ²)`, represented on the computational product basis
`Qubit × Qubit × Qubit` with `Qubit = Fin 2`: a matrix on `H` is `Matrix Idx Idx ℂ`.

* `IsPSD ρ` says `ρ` is Hermitian and `⟨x, ρ x⟩ ≥ 0` for every `x : Idx → ℂ` (positive semidefinite).
* `ptA`, `ptB`, `ptC` are the partial transposes on the first, second and third qubit,
  `ρ^Γ_r i j = ρ (i with i_r replaced by j_r) (j with j_r replaced by i_r)`.
* `FullySeparable ρ` says `ρ` is a finite convex combination `∑ i, w i • proj (a i) (b i) (c i)` of
  projectors `|a ⊗ b ⊗ c⟩⟨a ⊗ b ⊗ c|` with nonnegative weights summing to one and unit vectors
  `a i, b i, c i : Qubit → ℂ`.
* `lambda0 = 1 - 1/√2`, `I 8 / 8` is `(1/8 : ℂ) • 1`.

The statement asks the problem's question: for every PPT density matrix `ρ` (Hermitian, positive
semidefinite, `Tr ρ = 1`, and the same for each of the three partial transposes) of rank exactly
four, is the white-noise mixture `(1 - λ₀) ρ + λ₀ I/8` at `λ₀ = 1 - 1/√2` fully separable? The file
states the affirmative answer, as the problem poses it; a proof or a refutation of this proposition
settles it.
-/

noncomputable section

namespace OMA.Physics.rank_four_ppt_white_noise

open Matrix

/-- The two-dimensional Hilbert space of one qubit, in the computational basis. -/
abbrev Qubit : Type := Fin 2

/-- The computational product basis `{0,1}^3` of `(ℂ²)⊗3`. -/
abbrev Idx : Type := Qubit × Qubit × Qubit

/-- The product vector `a ⊗ b ⊗ c` in the computational product basis. -/
def prodVec (a b c : Qubit → ℂ) : Idx → ℂ := fun i => a i.1 * b i.2.1 * c i.2.2

/-- The projector `|a ⊗ b ⊗ c⟩⟨a ⊗ b ⊗ c|` onto a product vector. -/
def proj (a b c : Qubit → ℂ) : Matrix Idx Idx ℂ :=
  Matrix.vecMulVec (prodVec a b c) (star (prodVec a b c))

/-- Hermitian and positive semidefinite: `⟨x, ρ x⟩` is real and nonnegative for every `x`. -/
def IsPSD (ρ : Matrix Idx Idx ℂ) : Prop :=
  ρ.IsHermitian ∧ ∀ x : Idx → ℂ, 0 ≤ Complex.re (star x ⬝ᵥ (ρ *ᵥ x))

/-- Partial transpose on the first qubit. -/
def ptA (ρ : Matrix Idx Idx ℂ) : Matrix Idx Idx ℂ :=
  fun i j => ρ (j.1, i.2.1, i.2.2) (i.1, j.2.1, j.2.2)

/-- Partial transpose on the second qubit. -/
def ptB (ρ : Matrix Idx Idx ℂ) : Matrix Idx Idx ℂ :=
  fun i j => ρ (i.1, j.2.1, i.2.2) (j.1, i.2.1, j.2.2)

/-- Partial transpose on the third qubit. -/
def ptC (ρ : Matrix Idx Idx ℂ) : Matrix Idx Idx ℂ :=
  fun i j => ρ (i.1, i.2.1, j.2.2) (j.1, j.2.1, i.2.2)

/-- Fully separable: a finite convex combination of product projectors of unit vectors. -/
def FullySeparable (ρ : Matrix Idx Idx ℂ) : Prop :=
  ∃ n : ℕ, ∃ w : Fin n → ℝ, ∃ a b c : Fin n → Qubit → ℂ,
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, ‖a i‖ = 1 ∧ ‖b i‖ = 1 ∧ ‖c i‖ = 1) ∧
      ρ = ∑ i, (w i : ℂ) • proj (a i) (b i) (c i)

/-- The GHZ-diagonal white-noise threshold `λ₀ = 1 - 1/√2`. -/
def lambda0 : ℝ := 1 - 1 / Real.sqrt 2

/-- The white-noise mixture `(1 - λ) ρ + λ I/8` of `ρ` at noise level `λ`. -/
def mix (ρ : Matrix Idx Idx ℂ) (lam : ℝ) : Matrix Idx Idx ℂ :=
  ((1 - lam : ℝ) : ℂ) • ρ + ((lam : ℝ) : ℂ) • ((1 / 8 : ℂ) • (1 : Matrix Idx Idx ℂ))

/-- For every PPT density matrix `ρ` of rank exactly four, the mixture `(1 - λ₀) ρ + λ₀ I/8` at
`λ₀ = 1 - 1/√2` is fully separable. -/
theorem main :
    ∀ ρ : Matrix Idx Idx ℂ,
      IsPSD ρ → IsPSD (ptA ρ) → IsPSD (ptB ρ) → IsPSD (ptC ρ) →
      ρ.trace = 1 → ρ.rank = 4 → FullySeparable (mix ρ lambda0) := by
  sorry

end OMA.Physics.rank_four_ppt_white_noise
