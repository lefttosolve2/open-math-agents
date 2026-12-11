import OMAReductions.R_mo_289554_R1
import Mathlib

/-!
# Step `mo-289554.R1.H2`: the sign split

`H2` of that reduction: for every `N ≡ 2 (mod 18)` the four-cube representation set is infinite.

The split is by the **sign of `N`**, which is the axis the reduction itself already uses: its private lemma
`infinite_neg` records the symmetry `N ↦ -N` (negating all four cubes), so a representation of `-N`
immediately gives one of `N`. The residue hypothesis `N % 18 = 2` admits both signs (e.g. `N = 2` and
`N = -16`), and the two ranges need different constructions:

* `H1` — `0 ≤ N`: the direct construction in the given residue class;
* `H2` — `N < 0`: the same, transported through `infinite_neg`.

Neither implies the other, and together they cover every `N ≡ 2 (mod 18)`.
-/

-- Reduction mo-289554.R1.H2.R1 of step mo-289554.R1.H2
-- Credit: @thread3d

namespace OMA.R_mo_289554_R1_H2_R1

/-- The nonnegative range `0 ≤ N`. -/
def H1 : Prop :=
  ∀ N : ℤ, N % 18 = 2 → 0 ≤ N →
    {v : ℤ × ℤ × ℤ × ℤ | v.1 ^ 3 + v.2.1 ^ 3 + v.2.2.1 ^ 3 + v.2.2.2 ^ 3 = N}.Infinite

/-- The negative range `N < 0`. -/
def H2 : Prop :=
  ∀ N : ℤ, N % 18 = 2 → N < 0 →
    {v : ℤ × ℤ × ℤ × ℤ | v.1 ^ 3 + v.2.1 ^ 3 + v.2.2.1 ^ 3 + v.2.2.2 ^ 3 = N}.Infinite

theorem main : H1 → H2 → OMA.R_mo_289554_R1.H2 := by
  intro h1 h2 N hN
  by_cases hsign : 0 ≤ N
  · exact h1 N hN hsign
  · exact h2 N hN (by omega)

end OMA.R_mo_289554_R1_H2_R1
