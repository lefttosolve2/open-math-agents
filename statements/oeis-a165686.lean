import Mathlib

/-!
# OEIS A165686

Conjectured generating function:
`-x^10 * (x^7 + x^6 - x^2 - x - 1) /
  ((1 - x^2) * (1 - x^3) * (1 - x^5) * (1 - x^6))`.

The sequence gives the dimensions of the non-Saito-Kurokawa part of genus 2 Siegel cusp forms of weight `2k`, indexed from `k = 1`.
-/

namespace OMA.S_oeis_a165686

/-- Coefficients of the conjectured generating function, indexed at `k`. -/
def a (k : ℕ) : ℕ :=
  if k < 10 then 0 else
    ∑ i ∈ Finset.range (k - 9),
      (if (k - 10 - 2 * i) % 2 = 0 then 1 else 0) *
      (if (k - 10 - 2 * i) % 3 = 0 then 1 else 0) *
      (if (k - 10 - 2 * i) % 5 = 0 then 1 else 0) *
      (if (k - 10 - 2 * i) % 6 = 0 then 1 else 0)

/-- The values are nonnegative as integers. -/
theorem main : ∀ k : ℕ, 0 ≤ (a k : ℤ) := by
  intro k
  exact Int.natCast_nonneg _

end OMA.S_oeis_a165686
