import Mathlib

/-!
# Minkowski's conjecture on products of inhomogeneous linear forms

Source: https://www.weizmann.ac.il/math/klartag/sites/math.klartag/files/uploads/Minkowski_42_revised_0.pdf
Credit: @haplesswanderer

Source text (catalogue entry for Minkowski's conjecture, Geometry of numbers; see the
reference PDF above for the full source page):

  "Conjecture (Minkowski): let L₁, …, Lₙ be real linear forms in n variables with
  determinant Δ ≠ 0, and let c₁, …, cₙ be arbitrary real numbers. Then there exist
  integers x₁, …, xₙ such that |L₁(x) − c₁| ⋯ |Lₙ(x) − cₙ| ≤ |Δ|/2ⁿ."

Formalization notes:
* A family L₁, …, Lₙ of real linear forms in n variables is encoded by its matrix
  A : Matrix (Fin n) (Fin n) ℝ: the i-th row `A i` is the coefficient vector of Lᵢ,
  so Lᵢ(x) = ∑ⱼ A i j * xⱼ = (Matrix.mulVec A x) i, the i-th component of the
  matrix-vector product. The determinant of the family is Δ = Matrix.det A, and the
  hypothesis Δ ≠ 0 is `Matrix.det A ≠ 0`.
* The pinned Mathlib has no `Matrix.dotRow`, so the forms are applied via
  `Matrix.mulVec`; by definition `(Matrix.mulVec A v) i` is the dot product of the
  i-th row of A with v, i.e. exactly Lᵢ(v).
* n is restricted to n ≥ 1, matching the source's reading of n linear forms in n
  variables (a positive number of variables); n = 0 is the degenerate empty family
  and is excluded.
* The shifts c₁, …, cₙ are an arbitrary family `c : Fin n → ℝ`, the unknowns an
  integer point `x : Fin n → ℤ` cast to ℝ termwise, |·| is the absolute value on ℝ,
  the product is the finite product over all i : Fin n, and 2ⁿ is `(2 : ℝ) ^ n`.
* The catalogue's remarks that the statement is equivalent to every translate of a
  unimodular lattice meeting ∏|yᵢ| ≤ 2⁻ⁿ, and that the bound is attained for the
  integer lattice with all cᵢ = 1/2, are commentary on the same claim, not extra
  assertions; they are not formalized here.
-/

namespace OMA.S_minkowski_product_linear_forms

theorem main : ∀ (n : ℕ), 1 ≤ n → (A : Matrix (Fin n) (Fin n) ℝ) → Matrix.det A ≠ 0 →
    (c : Fin n → ℝ) → ∃ (x : Fin n → ℤ),
    (∏ i : Fin n, |Matrix.mulVec A (fun j => (x j : ℝ)) i - c i|) ≤
      |Matrix.det A| / (2 : ℝ) ^ n := by
  sorry

end OMA.S_minkowski_product_linear_forms
