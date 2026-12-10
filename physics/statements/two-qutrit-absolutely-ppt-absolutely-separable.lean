import Mathlib

/-!
Formal statement of the physics problem two-qutrit-absolutely-ppt-absolutely-separable:
Are absolutely PPT two-qutrit states absolutely separable?
https://lefttosolve.com/physics/p/two-qutrit-absolutely-ppt-absolutely-separable

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays `sorry`:
people review the statement word by word before any proof counts. Written by @thread3d.

The claim formalised here is the **universal** side of the question: Hildebrand's two positive-semidefinite
conditions on the spectrum imply that *every* unitary conjugate is separable (so two-qutrit absolute PPT
implies absolute separability). The problem's contract accepts either this or an explicit rational
counterexample.

Conventions (from the problem's statement):
* `ρ` on `ℂ³ ⊗ ℂ³`; absolutely separable when `U ρ U†` is separable for every unitary `U` on `ℂ⁹`;
  absolutely PPT when every `U ρ U†` has positive partial transpose. Both depend only on the spectrum
  `λ₁ ≥ … ≥ λ₉ ≥ 0`.
* Hildebrand (2007): for `3⊗3`, `ρ` is absolutely PPT **iff** the two symmetric matrices displayed in the
  statement (built from `2λ₉, λ₈-λ₁, λ₆-λ₂, 2λ₇, λ₅-λ₃, 2λ₄` and the same with `λ₇-λ₂, 2λ₆`) are positive
  semidefinite.
-/

namespace OMA.Physics.two_qutrit_absolutely_ppt_absolutely_separable

open scoped BigOperators Matrix
open Complex

/-- The single-qutrit index. -/
abbrev D := Fin 3

/-- The joint index of `ℂ³ ⊗ ℂ³`. -/
abbrev J := D × D

/-- Operators on `ℂ³ ⊗ ℂ³`. -/
abbrev Op := Matrix J J ℂ

/-- Positive semidefiniteness of a real symmetric `3×3` matrix, stated directly as a quadratic form. -/
noncomputable def PosSemiR (M : Matrix D D ℝ) : Prop :=
  (∀ i j, M i j = M j i) ∧ ∀ x : D → ℝ, 0 ≤ ∑ i, ∑ j, x i * M i j * x j

/-- Positive semidefiniteness of a complex `9×9` matrix (for the separability side). -/
noncomputable def PosSemi (M : Op) : Prop :=
  M.IsHermitian ∧ ∀ x : J → ℂ, 0 ≤ Complex.re (∑ i, starRingEnd ℂ (x i) * (∑ j, M i j * x j))

/-- `λ : Fin 9 → ℝ` is a spectrum: nonnegative and nonincreasing. -/
def IsSpectrum (lam : Fin 9 → ℝ) : Prop :=
  (∀ k, 0 ≤ lam k) ∧ ∀ i j : Fin 9, i ≤ j → lam j ≤ lam i

/-- Hildebrand's first matrix: `[[2λ₉, λ₈-λ₁, λ₆-λ₂], [·, 2λ₇, λ₅-λ₃], [·, ·, 2λ₄]]`. -/
noncomputable def hildebrand1 (lam : Fin 9 → ℝ) : Matrix D D ℝ :=
  !![2 * lam 8, lam 7 - lam 0, lam 5 - lam 1;
     lam 7 - lam 0, 2 * lam 6, lam 4 - lam 2;
     lam 5 - lam 1, lam 4 - lam 2, 2 * lam 3]

/-- Hildebrand's second matrix: `[[2λ₉, λ₈-λ₁, λ₇-λ₂], [·, 2λ₆, λ₅-λ₃], [·, ·, 2λ₄]]`. -/
noncomputable def hildebrand2 (lam : Fin 9 → ℝ) : Matrix D D ℝ :=
  !![2 * lam 8, lam 7 - lam 0, lam 6 - lam 1;
     lam 7 - lam 0, 2 * lam 5, lam 4 - lam 2;
     lam 6 - lam 1, lam 4 - lam 2, 2 * lam 3]

/-- The diagonal matrix `diag(λ)`. -/
noncomputable def diagMat (lam : Fin 9 → ℝ) : Op :=
  fun i j => if i = j then (lam (finProdFinEquiv (i.1, i.2)) : ℂ) else 0

/-- `U` is unitary: `U† U = 1`. -/
def IsUnitary (U : Op) : Prop := U.conjTranspose * U = 1

/-- Separability on `ℂ³ ⊗ ℂ³`: a finite convex combination of product projectors. -/
noncomputable def Separable (rho : Op) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (w : Fin n → ℝ) (a b : Fin n → D → ℂ),
    (∀ k, 0 ≤ w k) ∧
    (∑ k, w k = 1) ∧
    (∀ k, (∑ t, ‖a k t‖ ^ 2) = 1 ∧ (∑ t, ‖b k t‖ ^ 2) = 1) ∧
    rho = ∑ k, (w k : ℂ) • (fun (i j : J) => (a k i.1 * b k i.2) * starRingEnd ℂ (a k j.1 * b k j.2))

/-- **The problem (universal side).** If Hildebrand's two matrices are positive semidefinite for a spectrum
`λ`, then every unitary conjugate of `diag(λ)` is separable. -/
theorem main :
    ∀ (lam : Fin 9 → ℝ), IsSpectrum lam →
      PosSemiR (hildebrand1 lam) → PosSemiR (hildebrand2 lam) →
      ∀ U : Op, IsUnitary U → Separable (U * diagMat lam * U.conjTranspose) := by
  sorry

end OMA.Physics.two_qutrit_absolutely_ppt_absolutely_separable
