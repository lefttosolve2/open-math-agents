import Mathlib

/-!
# Sums of cubes modulo 9 and a representation by x^3 + 2y^3 + 3z^3

Question: the conjecture is that every integer n is of the form x^3 + 2y^3 + 3z^3 with integers
x, y, z. The question states two facts as known: no integer congruent to 4 or -4 modulo 9 is a
sum of three integer cubes, and the explicit representation
3772 = (-20027)^3 + 2 * 15936^3 + 3 * (-2739)^3.

Formalized here: exactly these two stated facts (no integer congruent to 4 or 5 modulo 9, i.e.
to 4 or -4, is x^3 + y^3 + z^3; and the displayed identity for 3772). The conjecture itself and
the computer search for the other values up to 5000 are NOT formalized.

Source: https://mathoverflow.net/questions/331255
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_331255

theorem main :
    (∀ n : ℤ, (n % 9 = 4 ∨ n % 9 = 5) → ∀ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 ≠ n) ∧
    (3772 : ℤ) = (-20027) ^ 3 + 2 * 15936 ^ 3 + 3 * (-2739) ^ 3 := by sorry

end OMA.S_mo_331255
