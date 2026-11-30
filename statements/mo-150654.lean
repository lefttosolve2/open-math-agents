import Mathlib

/-!
# The number of products of two L-bit numbers

Source: https://mathoverflow.net/questions/150654
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question asks for the size of the image of the multiplication map
[0, 2^L) x [0, 2^L) -> [0, 2^(2L)) and mentions that the exact value is known
for small L (OEIS A027417). We formalize only the finite special cases
L = 1, ..., 5: the number of distinct products x*y with 0 <= x, y < 2^L is
2, 7, 26, 90, 340 respectively (computed from the definition of the image
below, not assumed). The asymptotic and bounding questions for large L are not
formalized.
-/

namespace OMA.S_mo_150654

/-- Number of distinct products `x * y` with `x, y ∈ [0, 2^L)`. -/
def prodCount (L : ℕ) : ℕ :=
  ((Finset.range (2 ^ L) ×ˢ Finset.range (2 ^ L)).image (fun p : ℕ × ℕ => p.1 * p.2)).card

theorem main : prodCount 1 = 2 ∧ prodCount 2 = 7 ∧ prodCount 3 = 26 ∧
    prodCount 4 = 90 ∧ prodCount 5 = 340 := by
  sorry

end OMA.S_mo_150654
