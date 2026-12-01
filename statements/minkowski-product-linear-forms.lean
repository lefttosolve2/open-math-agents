import Mathlib

/-!
# Minkowski's conjecture on products of inhomogeneous linear forms

Source: https://www.weizmann.ac.il/math/klartag/sites/math.klartag/files/uploads/Minkowski_42_revised_0.pdf
Credit: @crapimge

Conjecture (Minkowski): let L₁, ..., Lₙ be real linear forms in n variables with determinant Δ ≠ 0,
and let c₁, ..., cₙ be arbitrary real numbers. Then there exist integers x₁, ..., xₙ such that
|L₁(x) - c₁| ⋯ |Lₙ(x) - cₙ| ≤ |Δ| / 2ⁿ. Equivalently, every translate of a unimodular lattice in ℝⁿ
meets the region ∏ |yᵢ| ≤ 2⁻ⁿ. The bound is attained for the integer lattice with all cᵢ = 1/2.
Minkowski proved n = 2; through Woods' conjecture and McMullen's theorem (J. Amer. Math. Soc. 18
(2005) 711-734) it was proved for n ≤ 9, and a computer-assisted induction by Ordentlich, Klartag and
Weiss proves it for n ≤ 42. Open for every n ≥ 43.

The statement below says: for every n ≥ 1, every real n by n matrix A with nonzero determinant, and
every real vector c, there is an integer vector x with the product of the |Lᵢ(x) - cᵢ| at most
|det A| / 2ⁿ, where Lᵢ(x) = Σⱼ Aᵢⱼ xⱼ.

Conventions:
* The linear forms are the rows of the matrix A, so Lᵢ(x) = Σⱼ Aᵢⱼ xⱼ and Δ = det A.
* n ≥ 1 is assumed; the source states the conjecture for n variables with n ≥ 1. For n = 0 the
  statement would be trivially true (empty product 1, |det| / 2⁰ = 1).
* The product is over the n forms and the bound is |det A| / 2ⁿ, with 2ⁿ read in the reals.
-/

namespace OMA.S_minkowski_product_linear_forms

/-- For every n ≥ 1, every real n by n matrix of nonzero determinant and every real vector c, some
integer vector x makes the product of the distances |Lᵢ(x) - cᵢ| at most |det A| / 2ⁿ. -/
theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ),
      1 ≤ n →
        A.det ≠ 0 →
          ∃ x : Fin n → ℤ,
            (∏ i : Fin n, |∑ j : Fin n, A i j * (x j : ℝ) - c i|) ≤ |A.det| / (2 : ℝ) ^ n := by
  sorry

end OMA.S_minkowski_product_linear_forms
