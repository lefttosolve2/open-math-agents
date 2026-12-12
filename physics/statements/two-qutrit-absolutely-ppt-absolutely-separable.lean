import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Are Absolutely PPT Two-Qutrit States Absolutely Separable?

Formal statement for `physics/statements/two-qutrit-absolutely-ppt-absolutely-separable.lean`.
Problem: https://lefttosolve.com/physics/p/two-qutrit-absolutely-ppt-absolutely-separable
-/

open scoped BigOperators Matrix ComplexOrder

namespace OMA.Physics.two_qutrit_absolutely_ppt_absolutely_separable

/-- Product computational-basis index type for `ℂ³ ⊗ ℂ³`. -/
abbrev QutritPair : Type := Fin 3 × Fin 3

/-- `9 × 9` complex matrices on `ℂ³ ⊗ ℂ³`. -/
abbrev Mat9 : Type := Matrix QutritPair QutritPair ℂ

/-- Row-major linear index `3 i + j ∈ Fin 9` of `(i, j) ∈ Fin 3 × Fin 3`. -/
def qutritPairToFin9 (p : QutritPair) : Fin 9 :=
  ⟨3 * p.1.val + p.2.val, by omega⟩

/-- Ordered nonincreasing `9`-point density-matrix spectrum `λ₀ ≥ λ₁ ≥ … ≥ λ₈ ≥ 0`, `∑ λ_k = 1`. -/
def IsOrderedNineSpectrum (lam : Fin 9 → ℝ) : Prop :=
  (∀ i j : Fin 9, i ≤ j → lam j ≤ lam i) ∧
  (∀ i : Fin 9, 0 ≤ lam i) ∧
  (∑ i : Fin 9, lam i) = 1

/-- Hildebrand's first `3 × 3` symmetric test matrix (0-indexed: `λ_k = lam ⟨k - 1⟩`). -/
def hildebrandMat1 (lam : Fin 9 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * lam 8,       lam 7 - lam 0,   lam 5 - lam 1;
     lam 7 - lam 0,   2 * lam 6,       lam 4 - lam 2;
     lam 5 - lam 1,   lam 4 - lam 2,   2 * lam 3]

/-- Hildebrand's second `3 × 3` symmetric test matrix (0-indexed: `λ_k = lam ⟨k - 1⟩`). -/
def hildebrandMat2 (lam : Fin 9 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![2 * lam 8,       lam 7 - lam 0,   lam 6 - lam 1;
     lam 7 - lam 0,   2 * lam 5,       lam 4 - lam 2;
     lam 6 - lam 1,   lam 4 - lam 2,   2 * lam 3]

/-- Hildebrand's exact PSD characterization of `3 ⊗ 3` absolutely PPT spectra. -/
def IsHildebrandSpectrum (lam : Fin 9 → ℝ) : Prop :=
  (hildebrandMat1 lam).PosSemidef ∧ (hildebrandMat2 lam).PosSemidef

/-- Diagonal `9 × 9` density matrix `diag(λ)` on `ℂ³ ⊗ ℂ³`. -/
def spectrumDiagMat (lam : Fin 9 → ℝ) : Mat9 :=
  Matrix.diagonal fun p ↦ (lam (qutritPairToFin9 p) : ℂ)

/-- Unitary `9 × 9` operator on `ℂ³ ⊗ ℂ³`. -/
def IsUnitary9 (U : Mat9) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1

/-- Unit vector in `ℂ³`. -/
def IsUnitVec3 (a : Fin 3 → ℂ) : Prop :=
  (∑ i : Fin 3, Complex.normSq (a i)) = 1

/-- Product state vector `a ⊗ b` on `ℂ³ ⊗ ℂ³`. -/
def productKet3x3 (a b : Fin 3 → ℂ) : QutritPair → ℂ :=
  fun p ↦ a p.1 * b p.2

/-- Rank-1 product projector `|a ⊗ b⟩⟨a ⊗ b|` on `ℂ³ ⊗ ℂ³`. -/
def productProj3x3 (a b : Fin 3 → ℂ) : Mat9 :=
  Matrix.of fun p q ↦ productKet3x3 a b p * star (productKet3x3 a b q)

/-- Separability of a two-qutrit operator: finite convex combination of rank-1 product projectors. -/
def IsSeparableTwoQutrit (ρ : Mat9) : Prop :=
  ∃ (L : ℕ) (w : Fin L → ℝ) (a b : Fin L → Fin 3 → ℂ),
    (∀ r : Fin L, 0 ≤ w r) ∧
    (∑ r : Fin L, w r) = 1 ∧
    (∀ r : Fin L, IsUnitVec3 (a r) ∧ IsUnitVec3 (b r)) ∧
    ρ = ∑ r : Fin L, (w r : ℂ) • productProj3x3 (a r) (b r)

/-- Is every absolutely PPT two-qutrit state (characterized by Hildebrand's two `3 × 3` PSD
conditions) absolutely separable across all global unitaries `U ∈ U(9)`? -/
theorem main :
    ∀ (lam : Fin 9 → ℝ),
      IsOrderedNineSpectrum lam →
      IsHildebrandSpectrum lam →
      ∀ (U : Mat9),
        IsUnitary9 U →
        IsSeparableTwoQutrit (U * spectrumDiagMat lam * Uᴴ) := by
  sorry

end OMA.Physics.two_qutrit_absolutely_ppt_absolutely_separable
