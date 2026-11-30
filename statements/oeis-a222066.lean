import Mathlib

/-!
# OEIS A222066: Decimal expansion of 1/sqrt(128).

Source: https://oeis.org/A222066

OEIS: "Conjectured to be center density of densest packing of equal spheres in five dimensions
(achieved for example by the D_5 lattice)."

Here: sqrt 128 = 8 sqrt 2, so the D_5 center density 1/sqrt(128) equals sqrt 2 / 16.
-/

namespace OMA.S_oeis_a222066

/-- Newton iteration for the integer square root, structurally recursive on the fuel. -/
def isqrtAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | f + 1, m, x => if (x + m / x) / 2 < x then isqrtAux f m ((x + m / x) / 2) else x

/-- Digits of `1/sqrt 128`, offset 0. -/
def a (n : ℕ) : ℕ :=
  isqrtAux (10 ^ (2 * n + 2) / 128) (10 ^ (2 * n + 2) / 128) (10 ^ (2 * n + 2) / 128) % 10

theorem main : Real.sqrt 128 = 8 * Real.sqrt 2 ∧ 1 / Real.sqrt 128 = Real.sqrt 2 / 16 := by
  sorry

end OMA.S_oeis_a222066
