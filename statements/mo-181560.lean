import Mathlib

/-!
# $q$-Deformed Quillen–Suslin Theorem for the Quantum Vector Spaces?

Source: https://mathoverflow.net/questions/181560
Credit: @King-ty

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_181560

/-- The defining relations `xᵢxⱼ = qxⱼxᵢ` for `i < j`. -/
def quantumRelation (n : ℕ) (q : ℂ) :
    FreeAlgebra ℂ (Fin n) → FreeAlgebra ℂ (Fin n) → Prop :=
  fun x y => ∃ i j : Fin n, i < j ∧
    x = FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j ∧
    y = q • (FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ i)

/-- The quantum polynomial algebra in `n` variables. -/
noncomputable def QuantumPolynomial (n : ℕ) (q : ℂ) :=
  (ringConGen (quantumRelation n q)).Quotient

noncomputable instance (n : ℕ) (q : ℂ) : Ring (QuantumPolynomial n q) :=
  inferInstanceAs (Ring (ringConGen (quantumRelation n q)).Quotient)

/-- The source asks about every `q ≠ 1`; non-roots of unity are only described
as the most interesting case, not as a restriction on `q`. -/
theorem main :
    ∀ (n : ℕ) (q : ℂ), q ≠ 1 →
      ∀ (M : Type) [AddCommGroup M] [Module (QuantumPolynomial n q) M],
        Module.Finite (QuantumPolynomial n q) M →
        Module.Projective (QuantumPolynomial n q) M →
        Module.Free (QuantumPolynomial n q) M := by
  sorry

end OMA.S_mo_181560
