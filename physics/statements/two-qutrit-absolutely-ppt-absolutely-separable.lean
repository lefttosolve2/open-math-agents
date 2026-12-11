import Mathlib

/-!
Formal statement of the physics problem two-qutrit-absolutely-ppt-absolutely-separable: Are
absolutely PPT two-qutrit states absolutely separable?
https://lefttosolve.com/physics/p/two-qutrit-absolutely-ppt-absolutely-separable

The state space is `ℂ³ ⊗ ℂ³`, represented on the product basis `Fin 3 × Fin 3`.

* `PSD ρ` is Hermitian positive semidefiniteness (spelled out as a quadratic form: Mathlib's
  `Matrix.PosSemidef` needs a `PartialOrder` on the scalars and `ℂ` has none).
* `PT2 ρ` is the partial transpose on the second factor, `ρ^Γ (i₁,i₂) (j₁,j₂) = ρ (i₁,j₂) (j₁,i₂)`.
* `Sep ρ` is separability for the bipartition `3 ⊗ 3`: a finite convex combination
  `∑ i, w i • |aᵢ ⊗ bᵢ⟩⟨aᵢ ⊗ bᵢ|` with `w i ≥ 0`, `∑ w i = 1` and unit vectors `aᵢ, bᵢ : Fin 3 → ℂ`.
* `AbsPPT ρ` : `U ρ Uᴴ` has positive partial transpose for every unitary `U` on `ℂ⁹`, i.e. both
  `U ρ Uᴴ` and its partial transpose are positive semidefinite.
* `AbsSep ρ` : `U ρ Uᴴ` is separable for every unitary `U` on `ℂ⁹`.

Both notions are the problem's definitions, with the unitary quantifier kept explicit, so the
statement needs no appeal to Hildebrand's spectral characterization (the two 3 × 3 matrices built
from the spectrum), which the problem quotes only as an equivalent form of absolute PPT.

`main` states the question's universal form: every absolutely PPT two-qutrit density matrix is
absolutely separable. A proof of `main` is the affirmative answer; a proof of `¬ main` is a
counterexample (an absolutely PPT state with an entangled unitary conjugate), which the contract
also accepts as settling the problem.
-/

noncomputable section

namespace OMA.Physics.two_qutrit_absolutely_ppt_absolutely_separable

open Matrix

/-- The product basis of `ℂ³ ⊗ ℂ³`. -/
abbrev Idx : Type := Fin 3 × Fin 3

/-- Hermitian and positive semidefinite `9 × 9` complex matrices. -/
def PSD (ρ : Matrix Idx Idx ℂ) : Prop :=
  ρ.IsHermitian ∧ ∀ x : Idx → ℂ, 0 ≤ Complex.re (star x ⬝ᵥ (ρ *ᵥ x))

/-- The partial transpose on the second factor of `ℂ³ ⊗ ℂ³`. -/
def PT2 (ρ : Matrix Idx Idx ℂ) : Matrix Idx Idx ℂ :=
  fun i j => ρ (i.1, j.2) (j.1, i.2)

/-- The product vector `a ⊗ b`. -/
def prodVec (a b : Fin 3 → ℂ) : Idx → ℂ := fun i => a i.1 * b i.2

/-- Separability for the bipartition `3 ⊗ 3`: a finite convex combination of product projectors. -/
def Sep (ρ : Matrix Idx Idx ℂ) : Prop :=
  ∃ n : ℕ, ∃ w : Fin n → ℝ, ∃ a b : Fin n → Fin 3 → ℂ,
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ i, ‖a i‖ = 1 ∧ ‖b i‖ = 1) ∧
      ρ = ∑ i, (w i : ℂ) • vecMulVec (prodVec (a i) (b i)) (star (prodVec (a i) (b i)))

/-- Absolutely PPT: every unitary conjugate has positive partial transpose. -/
def AbsPPT (ρ : Matrix Idx Idx ℂ) : Prop :=
  ∀ U : Matrix Idx Idx ℂ, U ∈ Matrix.unitaryGroup Idx ℂ →
    PSD (U * ρ * Uᴴ) ∧ PSD (PT2 (U * ρ * Uᴴ))

/-- Absolutely separable: every unitary conjugate is separable. -/
def AbsSep (ρ : Matrix Idx Idx ℂ) : Prop :=
  ∀ U : Matrix Idx Idx ℂ, U ∈ Matrix.unitaryGroup Idx ℂ → Sep (U * ρ * Uᴴ)

/-- Every absolutely PPT two-qutrit state is absolutely separable. -/
theorem main :
    ∀ ρ : Matrix Idx Idx ℂ, PSD ρ → ρ.trace = 1 → AbsPPT ρ → AbsSep ρ := by
  sorry

end OMA.Physics.two_qutrit_absolutely_ppt_absolutely_separable
