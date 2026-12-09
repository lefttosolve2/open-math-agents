import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Description of determinantal varieties in `ℙ^n` that are linear sections of determinantal varieties in `ℙ^{n+1}`

Source: https://mathoverflow.net/questions/390994

Let `k` be an algebraically closed field of characteristic `0`. To an `n`-tuple `(A_1, ..., A_n)`
of `n × n` matrices over `k` one associates the degree-`n` determinantal hypersurface in
`ℙ^{n-1}_k` cut out by `det(y_1 A_1 + ... + y_n A_n) = 0`. Given a linear map `G : k^r → k^n` of
rank `r < n`, pulling back along `y = G x` yields a linear section in `ℙ^{r-1}_k` cut out by the
degree-`n` determinantal polynomial `det(∑_{j=1}^r x_j (∑_{i=1}^n G_{ij} A_i))`.

The question asks whether, for a fixed sufficiently generic `n`-tuple `(A_1, ..., A_n)` of
invertible `n × n` matrices over `k`, a Zariski-generic determinantal hypersurface of degree `n`
in `ℙ^{r-1}_k` (with `2 ≤ r < n`) arises as a linear section of the determinantal hypersurface of
`(A_1, ..., A_n)` in `ℙ^{n-1}_k`.
-/

namespace OMA.S_mo_390994

/-- The homogeneous determinantal polynomial `det(∑ j, x_j B_j)` in `m` variables attached to an
`m`-tuple `B` of `n × n` matrices over `k`. -/
noncomputable def detForm {k : Type*} [CommRing k] {n m : ℕ}
    (B : Fin m → Matrix (Fin n) (Fin n) k) : MvPolynomial (Fin m) k :=
  (Matrix.of fun p q : Fin n =>
    ∑ j : Fin m, MvPolynomial.C (B j p q) * MvPolynomial.X j).det

/-- Pullback of an `n`-tuple `A` of `n × n` matrices along `y = G x` for an `n × r` matrix `G`,
yielding the `r`-tuple `j ↦ ∑ i, G_{ij} A_i`. -/
def pullbackPencil {k : Type*} [CommRing k] {n r : ℕ}
    (A : Fin n → Matrix (Fin n) (Fin n) k) (G : Matrix (Fin n) (Fin r) k) :
    Fin r → Matrix (Fin n) (Fin n) k :=
  fun j => ∑ i : Fin n, G i j • A i

/-- Two homogeneous polynomials in `r` variables define the same projective zero locus in
`ℙ^{r-1}(k)`. -/
def SameProjZeroLocus {k : Type*} [CommRing k] {r : ℕ}
    (P Q : MvPolynomial (Fin r) k) : Prop :=
  ∀ x : Fin r → k, x ≠ 0 → (MvPolynomial.eval x P = 0 ↔ MvPolynomial.eval x Q = 0)

/-- The determinantal hypersurface `V(det(∑ j, x_j B_j)) ⊆ ℙ^{r-1}(k)` is a linear section of
`V(det(∑ i, y_i A_i)) ⊆ ℙ^{n-1}(k)` via a rank-`r` matrix `G` (incorporating any projective
change of coordinates on `ℙ^{r-1}(k)`). -/
def IsLinearSectionOf {k : Type*} [Field k] {n r : ℕ}
    (A : Fin n → Matrix (Fin n) (Fin n) k)
    (B : Fin r → Matrix (Fin n) (Fin n) k) : Prop :=
  ∃ G : Matrix (Fin n) (Fin r) k,
    G.rank = r ∧ SameProjZeroLocus (detForm B) (detForm (pullbackPencil A G))

/-- For an algebraically closed field `k` of characteristic `0` and `2 ≤ r < n`, there exists an
`n`-tuple `A` of invertible `n × n` matrices over `k` such that every non-degenerate `r`-tuple `B`
in a non-empty Zariski open subset of the space of `r`-tuples of `n × n` matrices defines a linear
section of the determinantal hypersurface of `A`. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (n r : ℕ),
      2 ≤ r → r < n →
      ∃ A : Fin n → Matrix (Fin n) (Fin n) k,
        (∀ i : Fin n, IsUnit (A i).det) ∧
        ∃ P : MvPolynomial (Fin r × Fin n × Fin n) k,
          P ≠ 0 ∧
          ∀ B : Fin r → Matrix (Fin n) (Fin n) k,
            MvPolynomial.eval (fun t => B t.1 t.2.1 t.2.2) P ≠ 0 →
            detForm B ≠ 0 →
            IsLinearSectionOf A B := by
  sorry

end OMA.S_mo_390994
