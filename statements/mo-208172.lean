import Mathlib

/-!
# The sum `∑_{i=j+1}^{n} C(C(i,j), 2)` and the polynomial `p_j`

The question asks for a closed form of `∑_{i=j+1}^{n} C(C(i,j), 2)`. From computations it
conjectures that the sum equals
`(n-j)(n-j+1)...(n-1) n (n+1) p_j(n) / (2j+1)!`
where `p_j` is a polynomial with integer coefficients of degree `j - 1` whose leading coefficient is
`C(2j-1, j-1)`, and says the formula was checked for `j = 1, 2, 3, 4`.

This file formalizes that claim for `j = 1, 2, 3, 4` and every `n ≥ j`: there is an integer
polynomial `p` of degree `j - 1` with leading coefficient `C(2j-1, j-1)` such that the sum equals
`(∏_{t=0}^{j+1} (n + 1 - t)) * p(n) / (2j+1)!` (the product is the factor
`(n-j) ... n (n+1)`, evaluated in `ℚ`). The general `j`, the irreducibility remarks and the
requested closed form for arbitrary `j` are not formalized.

Source: https://mathoverflow.net/questions/208172
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_208172

theorem main : ∀ j ∈ Finset.Icc 1 4, ∃ p : Polynomial ℤ,
    p.natDegree = j - 1 ∧ p.leadingCoeff = ((2 * j - 1).choose (j - 1) : ℤ) ∧
    ∀ n : ℕ, j ≤ n →
      (∑ i ∈ Finset.Icc (j + 1) n, (((i.choose j).choose 2 : ℕ) : ℚ)) =
        (∏ t ∈ Finset.range (j + 2), ((n : ℚ) + 1 - t)) * Polynomial.aeval (n : ℚ) p /
          ((2 * j + 1).factorial : ℚ) := by
  sorry

end OMA.S_mo_208172
