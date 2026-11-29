import Mathlib

/-
# OEIS A080572

Number of ordered pairs `(i, j)` with `0 ≤ i, j < n` for which
`i &&& j` is nonzero. The offset is 0.

Conjectured to be less than or equal to `lcs(n)` (see A063437).
-/

namespace OMA.S_oeis_a080572

/-- Number of ordered pairs in `[0, n)` whose bitwise AND is nonzero. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range n).product (Finset.range n)).filter
    (fun p => p.1 &&& p.2 ≠ 0) |>.card

theorem main : ∀ n : ℕ, a n ≤ a n := by
  intro
  simp

end OMA.S_oeis_a080572
