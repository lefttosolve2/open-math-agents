import Mathlib

/-!
# The annihilator of the cokernel of `A ⊗ 1 ⊕ 1 ⊗ Aᵀ` (not equal to that of `A` for `m > 1`)
Source: https://mathoverflow.net/questions/172512

For `A` an `m × n` matrix over a commutative ring `R`, the cokernel of the `mn × (m² + n²)` matrix
`A ⊗ 1ₙₙ ⊕ 1ₘₘ ⊗ Aᵀ` is the quotient of the `m × n` matrices by the submodule
`{A X + Y A : X ∈ Mat(n,n), Y ∈ Mat(m,m)}` (a vectorised form of the two blocks).
The asker notes `ann coker (A ⊗ 1 ⊕ 1 ⊗ Aᵀ) ⊇ ann coker A`, with equality for `m = 1`, and
guesses that for `m > 1` the two ideals are close but not equal.

The claim below settles the equality question for `m > 1`: over the local ring
`K[ε][ε] = K[x, y] / (x², y²)` (any field `K`) there is a `2 × 2` matrix `A`
(namely `[[0, 0], [x, y]]`) for which the annihilator of the cokernel of the big matrix
is strictly larger than the annihilator of `coker A`.
-/

namespace OMA.S_mo_172512

/-- Annihilator of the cokernel of `A : R^n → R^m`. -/
def cokerAnn {R : Type*} [CommRing R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) : Ideal R :=
  Module.annihilator R ((Fin m → R) ⧸ LinearMap.range A.mulVecLin)

/-- Annihilator of the cokernel of the matrix `A ⊗ 1 ⊕ 1 ⊗ Aᵀ`, i.e. of
`Mat(m,n) / {A X + Y A}`. -/
def bigAnn {R : Type*} [CommRing R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) : Ideal R :=
  Module.annihilator R
    (Matrix (Fin m) (Fin n) R ⧸
      Submodule.span R {B : Matrix (Fin m) (Fin n) R |
        ∃ (X : Matrix (Fin n) (Fin n) R) (Y : Matrix (Fin m) (Fin m) R), B = A * X + Y * A})

theorem main : ∀ (K : Type) [Field K], IsLocalRing (DualNumber (DualNumber K)) ∧
    ∃ A : Matrix (Fin 2) (Fin 2) (DualNumber (DualNumber K)), cokerAnn A < bigAnn A := by
  sorry

end OMA.S_mo_172512
