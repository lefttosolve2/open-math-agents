import Mathlib

/-!
# The Jarlskog invariant as the determinant of a commutator
Source: https://mathoverflow.net/questions/307106
The asker wants a conceptual meaning of the Jarlskog invariant
`J = Im (u₁₁ u₂₂ conj u₁₂ conj u₂₁)` of a `3 × 3` unitary matrix `U`.
Claim (the classical commutator characterisation of J, due to Jarlskog): if `A = diag a` and
`B = U diag(b) U*` are the two Hermitian matrices whose eigenbases are related by `U`, then
`det [A, B] = 2 i J (a₁-a₂)(a₂-a₃)(a₃-a₁) (b₁-b₂)(b₂-b₃)(b₃-b₁)`.
So `J` is exactly the unique invariant measuring the non-commutativity of the two Hermitian matrices,
independent of the phase conventions of the rows and columns of `U`.
-/

namespace OMA.S_mo_307106

theorem main : ∀ (U : Matrix (Fin 3) (Fin 3) ℂ), U ∈ Matrix.unitaryGroup (Fin 3) ℂ →
    ∀ (a b : Fin 3 → ℝ),
    Matrix.det (Matrix.diagonal (fun i => (a i : ℂ)) * (U * Matrix.diagonal (fun i => (b i : ℂ)) * U.conjTranspose)
        - (U * Matrix.diagonal (fun i => (b i : ℂ)) * U.conjTranspose) * Matrix.diagonal (fun i => (a i : ℂ)))
      = 2 * Complex.I
        * ((U 0 0 * U 1 1 * star (U 0 1) * star (U 1 0)).im : ℂ)
        * (((a 0 - a 1) * (a 1 - a 2) * (a 2 - a 0) : ℝ) : ℂ)
        * (((b 0 - b 1) * (b 1 - b 2) * (b 2 - b 0) : ℝ) : ℂ) := by
  sorry

end OMA.S_mo_307106
