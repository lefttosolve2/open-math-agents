import Mathlib

/-!
Formal statement of the physics problem two-qutrit-absolutely-ppt-absolutely-separable:
Are absolutely PPT two-qutrit states absolutely separable?
https://lefttosolve.com/physics/p/two-qutrit-absolutely-ppt-absolutely-separable

State the problem EXACTLY (same system, quantities, limits and conventions). The body of main stays
`sorry`: people review the statement word by word before any proof counts. Written by @tarnhold.
-/

namespace OMA.Physics.two_qutrit_absolutely_ppt_absolutely_separable

open scoped Matrix BigOperators ComplexOrder

/-- A density matrix on `ℂ³ ⊗ ℂ³` (indexed by `Fin 3 × Fin 3`) is a positive semidefinite matrix
of trace `1`. -/
def IsDensityMatrix (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Partial transpose on the second qutrit of a bipartite operator on `ℂ³ ⊗ ℂ³`. -/
def partialTranspose (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  fun p q => ρ (p.1, q.2) (q.1, p.2)

/-- A state on `ℂ³ ⊗ ℂ³` has positive partial transpose (PPT) if its partial transpose is
positive semidefinite. -/
def IsPPT (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef

/-- A density matrix on `ℂ³ ⊗ ℂ³` is separable if it is a finite convex combination of product
density matrices `σA ⊗ σB`. -/
def IsSeparable (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ)
    (σA σB : Fin k → Matrix (Fin 3) (Fin 3) ℂ),
    (∀ i, 0 ≤ p i) ∧
    (∑ i, p i = 1) ∧
    (∀ i, (σA i).PosSemidef ∧ (σA i).trace = 1) ∧
    (∀ i, (σB i).PosSemidef ∧ (σB i).trace = 1) ∧
    ρ = ∑ i, (p i : ℂ) • Matrix.kroneckerMap (· * ·) (σA i) (σB i)

/-- A density matrix `ρ` on `ℂ³ ⊗ ℂ³` is absolutely PPT if `U ρ U†` is PPT for every unitary `U`
on `ℂ³ ⊗ ℂ³`. -/
def IsAbsolutelyPPT (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) : Prop :=
  IsDensityMatrix ρ ∧
    ∀ U : Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ,
      IsPPT ((U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) * ρ *
        (U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)ᴴ)

/-- A density matrix `ρ` on `ℂ³ ⊗ ℂ³` is absolutely separable if `U ρ U†` is separable for every
unitary `U` on `ℂ³ ⊗ ℂ³`. -/
def IsAbsolutelySeparable (ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) : Prop :=
  IsDensityMatrix ρ ∧
    ∀ U : Matrix.unitaryGroup (Fin 3 × Fin 3) ℂ,
      IsSeparable ((U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ) * ρ *
        (U : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ)ᴴ)

/-- Every absolutely PPT two-qutrit state is absolutely separable. -/
theorem main :
    ∀ ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ,
      IsAbsolutelyPPT ρ → IsAbsolutelySeparable ρ := by
  sorry

end OMA.Physics.two_qutrit_absolutely_ppt_absolutely_separable
