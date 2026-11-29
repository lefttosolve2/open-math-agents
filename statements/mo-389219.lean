import Mathlib

namespace OMA.S_mo_389219

noncomputable def polynomialMap {d : ℕ} (F : Fin d → MvPolynomial (Fin d) ℚ) :
    (Fin d → ℂ) → (Fin d → ℂ) :=
  fun x i => MvPolynomial.eval₂ (algebraMap ℚ ℂ) x (F i)

def roots {d : ℕ} (F : Fin d → MvPolynomial (Fin d) ℚ) (n : ℕ) :
    Set (Fin d → ℂ) :=
  {x | (polynomialMap F)^[n] x = 0}

/-- Finiteness of the complex zero sets of iterated square rational polynomial
systems. When the preceding zero set is finite, finiteness at the next
iteration is equivalent to finiteness of each fiber over that zero set.
Finite fibers suffice for every iterate. A finite first zero set alone does
not suffice, even in dimension two. -/
theorem main :
    (∀ (d n : ℕ) (F : Fin d → MvPolynomial (Fin d) ℚ),
      (roots F n).Finite →
      ((roots F (n + 1)).Finite ↔
        ∀ y ∈ roots F n, (polynomialMap F ⁻¹' {y}).Finite)) ∧
    (∀ (d : ℕ) (F : Fin d → MvPolynomial (Fin d) ℚ),
      (∀ y, (polynomialMap F ⁻¹' {y}).Finite) → ∀ n, (roots F n).Finite) ∧
    (∃ F : Fin 2 → MvPolynomial (Fin 2) ℚ,
      (roots F 1).Nonempty ∧ (roots F 1).Finite ∧ (roots F 2).Infinite) := by
  sorry

end OMA.S_mo_389219
