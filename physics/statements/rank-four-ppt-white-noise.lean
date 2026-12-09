import Mathlib

/-!
# White-noise robustness of rank-four three-qubit PPT states

Source: https://lefttosolve.com/physics/p/rank-four-ppt-white-noise
Credit: @theopavlove

Setup, as in the problem statement.  The Hilbert space is `H = (ℂ²)^{⊗3}`, whose computational
product basis is indexed by `Idx := Fin 3 → Fin 2` (the three qubits are the three coordinates, each
in `{0,1}`), and `Mat := Matrix Idx Idx ℂ`.

* `partialTranspose r ρ` is the partial transpose on qubit `r`, defined exactly as in the statement:
  `(ρ^{Γ_r})_{ij} = ρ_{i[r ← j_r], j[r ← i_r]}`, written with `Function.update` (replacing the `r`-th
  coordinate of `i` by `j r`, and the `r`-th coordinate of `j` by `i r`).
* `IsDensity ρ` is `ρ` Hermitian, positive semidefinite, and `Tr ρ = 1`.  (`Matrix.PosSemidef`
  already contains hermiticity, so the first conjunct is redundant but matches the wording.)
* `IsPPT ρ` is a density matrix whose three partial transposes are positive semidefinite (hence
  Hermitian as well).
* `IsProductProjector P` is `P = |a ⊗ b ⊗ c⟩⟨a ⊗ b ⊗ c|` for unit vectors `a, b, c ∈ ℂ²`, spelled out
  entrywise with the normalisations `∑ ‖a x‖² = ∑ ‖b x‖² = ∑ ‖c x‖² = 1`.
* `FullySeparable ρ` is a finite convex combination of product projectors, with `L ≥ 1`, `p ≥ 0`,
  `∑ p = 1` — a finite-outcome decomposition, as the statement requires.
* `whiteNoise ρ λ = (1 - λ) • ρ + λ • (1/8) • 1` is the mixture with white noise `I₈/8`, and
  `lambda0 = 1 - 1/√2` is the value `λ₀` in the question.

The statement below asks: for every rank-four PPT density matrix `ρ` on `H`, is the mixture
`(1 - λ₀) ρ + λ₀ I₈/8` fully separable at `λ₀ = 1 - 1/√2`?  This is the assertion to prove or
disprove; a disproof is the negation, i.e. an explicit rank-four PPT density matrix whose mixture at
that visibility is not fully separable.
-/

noncomputable section

open scoped ComplexOrder

namespace OMA.Physics.rank_four_ppt_white_noise

/-- The product basis index set `{0,1}^{⊗3}`: three qubits, each with two levels. -/
abbrev Idx : Type := Fin 3 → Fin 2

/-- `8 × 8` complex matrices on `H = (ℂ²)^{⊗3}`. -/
abbrev Mat : Type := Matrix Idx Idx ℂ

/-- The partial transpose on qubit `r`: `(ρ^{Γ_r})_{ij} = ρ_{i[r ← j_r], j[r ← i_r]}`. -/
def partialTranspose (r : Fin 3) (ρ : Mat) : Mat :=
  fun i j => ρ (Function.update i r (j r)) (Function.update j r (i r))

/-- `ρ` is a density matrix: Hermitian, positive semidefinite, of trace one. -/
def IsDensity (ρ : Mat) : Prop :=
  ρ.IsHermitian ∧ ρ.PosSemidef ∧ ρ.trace = 1

/-- `ρ` is PPT across the three single-qubit cuts: it is a density matrix and its three partial
transposes are positive semidefinite. -/
def IsPPT (ρ : Mat) : Prop :=
  IsDensity ρ ∧ ∀ r : Fin 3, (partialTranspose r ρ).PosSemidef

/-- `P` is the projector onto a product vector `a ⊗ b ⊗ c` of unit vectors. -/
def IsProductProjector (P : Mat) : Prop :=
  ∃ a b c : Fin 2 → ℂ,
    (∑ x, ‖a x‖ ^ 2 = 1) ∧ (∑ x, ‖b x‖ ^ 2 = 1) ∧ (∑ x, ‖c x‖ ^ 2 = 1) ∧
      ∀ i j : Idx,
        P i j = a (i 0) * b (i 1) * c (i 2) * star (a (j 0) * b (j 1) * c (j 2))

/-- `ρ` is fully separable: a finite convex combination of product projectors. -/
def FullySeparable (ρ : Mat) : Prop :=
  ∃ (L : ℕ) (_ : 1 ≤ L) (p : Fin L → ℝ) (P : Fin L → Mat),
    (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
      (∀ j, IsProductProjector (P j)) ∧ ∀ i j : Idx, ρ i j = ∑ k, (p k : ℂ) * P k i j

/-- Mixing `ρ` with white noise: `(1 - λ) ρ + λ I₈/8`. -/
def whiteNoise (ρ : Mat) (lam : ℝ) : Mat :=
  ((1 : ℂ) - (lam : ℂ)) • ρ + ((lam : ℂ) * (1 / 8 : ℂ)) • (1 : Mat)

/-- The visibility `λ₀ = 1 - 1/√2` of the question. -/
def lambda0 : ℝ := 1 - 1 / Real.sqrt 2

/-- The question: is `(1 - λ₀) ρ + λ₀ I₈/8` fully separable at `λ₀ = 1 - 1/√2` for every PPT
density matrix `ρ` on `(ℂ²)^{⊗3}` of rank exactly four?  A disproof is a rank-four PPT `ρ` whose
mixture at this visibility is not fully separable. -/
theorem main :
    ∀ ρ : Mat, IsPPT ρ → Matrix.rank ρ = 4 → FullySeparable (whiteNoise ρ lambda0) := by
  sorry

end OMA.Physics.rank_four_ppt_white_noise
