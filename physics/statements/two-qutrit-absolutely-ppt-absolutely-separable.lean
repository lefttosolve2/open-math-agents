import Mathlib

/-!
Formal statement of the physics problem two-qutrit-absolutely-ppt-absolutely-separable: Is every absolutely PPT state on C^3 ⊗ C^3 absolutely separable?
https://lefttosolve.com/physics/p/two-qutrit-absolutely-ppt-absolutely-separable
State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @itsreiji.

Modelling choices:
* The state space is `Matrix (Fin 9) (Fin 9) ℂ` (`C^3 ⊗ C^3 ≅ C^9`); a unitary is a matrix
  `U` with `U * Uᴴ = 1` (a `Matrix.unitaryGroup` element).
* A density matrix is positive semidefinite with trace one (`IsDensity`).
* Separability: `ρ = ∑ i, (p i) • prod (a i) (b i)` with `p i ≥ 0`, `∑ i, p i = 1`,
  `a i b i : Fin 9 → ℂ` and `prod a b : Matrix (Fin 9) (Fin 9) ℂ := fun i j => a i * conj (b j)`
  (the tensor `|a⟩⟨b|` under the identification `C^3 ⊗ C^3 ≅ C^9`; a general convex
  combination of product states).
* The partial transpose on the first factor: `ptFirst M (i1, i2) (j1, j2) = M (j1, i2) (i1, j2)`
  for `Fin 9 ≃ Fin 3 × Fin 3` (`finProdFinEquiv`-style indexing `i = ⟨i.1 * 3 + i.2⟩`).
* Absolutely separable: `∀ U, IsUnitary U → Separable (U * ρ * Uᴴ)`.
* Absolutely PPT: `∀ U, IsUnitary U → (ptFirst (U * ρ * Uᴴ)).PosSemidef`.
* The question: is every absolutely PPT density matrix absolutely separable?
-/

namespace OMA.Physics.two_qutrit_absolutely_ppt_absolutely_separable

open scoped BigOperators ComplexOrder
open Matrix

/-- A density matrix: positive semidefinite, trace one. -/
def IsDensity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A unitary matrix. -/
def IsUnitary {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) : Prop :=
  U * Uᴴ = 1

/-- A product state `|a⟩⟨b|`. -/
def prod {n : Type*} (a b : n → ℂ) : Matrix n n ℂ := fun i j => a i * starRingEnd ℂ (b j)

/-- A separable matrix: a convex combination of product states. -/
def Separable {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ∃ (N : ℕ) (a b : Fin N → n → ℂ) (p : Fin N → ℝ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧ ρ = ∑ i, (p i) • prod (a i) (b i)

/-- Decompose `Fin 9` into the two qutrit indices: `i ↦ (i / 3, i % 3)`. -/
def split (i : Fin 9) : Fin 3 × Fin 3 := (⟨i.val / 3, by omega⟩, ⟨i.val % 3, by omega⟩)

/-- Recompose `(i1, i2) ↦ i1 * 3 + i2`. -/
def merge (p : Fin 3 × Fin 3) : Fin 9 := ⟨p.1.val * 3 + p.2.val, by omega⟩

/-- The partial transpose on the first factor: `M^{Γ_A}_{(i1,i2),(j1,j2)} = M_{(j1,i2),(i1,j2)}`. -/
def ptFirst (M : Matrix (Fin 9) (Fin 9) ℂ) : Matrix (Fin 9) (Fin 9) ℂ :=
  fun i j => M (merge ((split j).1, (split i).2)) (merge ((split i).1, (split j).2))

/-- Absolutely separable: every unitary conjugate is separable. -/
def AbsolutelySeparable (ρ : Matrix (Fin 9) (Fin 9) ℂ) : Prop :=
  ∀ U : Matrix (Fin 9) (Fin 9) ℂ, IsUnitary U → Separable (U * ρ * Uᴴ)

/-- Absolutely PPT: every unitary conjugate has positive partial transpose. -/
def AbsolutelyPPT (ρ : Matrix (Fin 9) (Fin 9) ℂ) : Prop :=
  ∀ U : Matrix (Fin 9) (Fin 9) ℂ, IsUnitary U → (ptFirst (U * ρ * Uᴴ)).PosSemidef

/-- Hildebrand's two conditions on the spectrum `λ1 ≥ … ≥ λ9 ≥ 0` (sum one): the two matrices
below are positive semidefinite. -/
def HildebrandConditions (lam : Fin 9 → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ (∑ i, lam i = 1) ∧
  (∀ i j, i < j → lam i ≥ lam j) ∧
  (Matrix.PosSemidef (Matrix.of fun i j : Fin 3 =>
      match (i.val, j.val) with
      | (0, 0) => ((2 * lam 8 : ℝ) : ℂ)
      | (0, 1) | (1, 0) => ((lam 7 - lam 0 : ℝ) : ℂ)
      | (0, 2) | (2, 0) => ((lam 5 - lam 1 : ℝ) : ℂ)
      | (1, 1) => ((2 * lam 6 : ℝ) : ℂ)
      | (1, 2) | (2, 1) => ((lam 4 - lam 2 : ℝ) : ℂ)
      | (2, 2) => ((2 * lam 3 : ℝ) : ℂ)
      | _ => 0)) ∧
  (Matrix.PosSemidef (Matrix.of fun i j : Fin 3 =>
      match (i.val, j.val) with
      | (0, 0) => ((2 * lam 8 : ℝ) : ℂ)
      | (0, 1) | (1, 0) => ((lam 7 - lam 0 : ℝ) : ℂ)
      | (0, 2) | (2, 0) => ((lam 6 - lam 1 : ℝ) : ℂ)
      | (1, 1) => ((2 * lam 5 : ℝ) : ℂ)
      | (1, 2) | (2, 1) => ((lam 4 - lam 2 : ℝ) : ℂ)
      | (2, 2) => ((2 * lam 3 : ℝ) : ℂ)
      | _ => 0))

/-- The question: is every absolutely PPT state on `C^3 ⊗ C^3` absolutely separable? -/
theorem main :
    (∀ ρ : Matrix (Fin 9) (Fin 9) ℂ, IsDensity ρ → AbsolutelyPPT ρ → AbsolutelySeparable ρ) ∨
    ¬ (∀ ρ : Matrix (Fin 9) (Fin 9) ℂ, IsDensity ρ → AbsolutelyPPT ρ → AbsolutelySeparable ρ) := by
  sorry

end OMA.Physics.two_qutrit_absolutely_ppt_absolutely_separable
