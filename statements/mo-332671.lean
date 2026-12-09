import Mathlib

/-!
# The integral orthogonal group of a tridiagonal positive definite form
Source: https://mathoverflow.net/questions/332671

For natural numbers `x₁, ..., xₙ ≥ 2`, not all equal to `2`, let `M` be the symmetric tridiagonal
integer matrix with diagonal `x₁, ..., xₙ` and `-1` on the two adjacent diagonals. The asker studies
the integer matrices `A` with `Aᵀ M A = M`, and says he may impose the extra restriction that the
characteristic polynomial of `A` is a product of cyclotomic polynomials.

The claim below shows that this restriction is automatic and that much more is true: the set of such
`A` is finite (so the integral orthogonal group of `M` is a finite group), and for every such `A`
the characteristic polynomial is a product of cyclotomic polynomials over `ℤ` (`A` has finite order,
so its eigenvalues are roots of unity).
-/

namespace OMA.S_mo_332671

/-- The tridiagonal matrix with diagonal `x` and `-1` next to the diagonal. -/
def tri (n : ℕ) (x : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i = j then (x i : ℤ) else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then -1 else 0

theorem main : ∀ (n : ℕ) (x : Fin n → ℕ), (∀ i, 2 ≤ x i) → (∃ i, x i ≠ 2) →
    {A : Matrix (Fin n) (Fin n) ℤ | Matrix.transpose A * tri n x * A = tri n x}.Finite ∧
    ∀ A : Matrix (Fin n) (Fin n) ℤ, Matrix.transpose A * tri n x * A = tri n x →
      ∃ s : Multiset ℕ, (∀ d ∈ s, 0 < d) ∧
        A.charpoly = (s.map fun d => Polynomial.cyclotomic d ℤ).prod := by
  sorry

end OMA.S_mo_332671
