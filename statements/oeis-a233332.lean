import Mathlib

/-!
# A233332: First coronas of a fixed rhombus with characteristics of n-fold rotational symmetry

Source: https://oeis.org/A233332
Credit: @bufoproover

For n ≥ 2 and 1 ≤ k ≤ ⌊n/2⌋, let A(n,k) count the first coronas of a fixed
unit-side rhombus with angles kπ/n and (n-k)π/n. The allowed tiles are
unit-side rhombi with angles jπ/n and (n-j)π/n for 1 ≤ j ≤ ⌊n/2⌋.
A first corona consists of the central tile and all tiles meeting its
boundary in an edge-to-edge, vertex-to-vertex tiling. Count distinct
placements around the fixed tile without identifying rotations or reflections.
([oeis.org](https://oeis.org/A233332))

The definition uses Jeffery's counting formula. Number the central vertices
cyclically from 0 to 3, starting at a vertex of angle kπ/n, and take edge i
from vertex i to vertex i+1, with indices modulo 4. Angles are measured in
units of π/n. The tile across edge i has angle e(i)+1 at vertex i, where
e(i) ranges from 0 to n-2, and has the supplementary angle at vertex i+1.
An edge assignment with a negative angular gap contributes zero. Otherwise,
fill each gap by an ordered composition of its angle into parts from 1 to
n-1, with one empty composition for a zero gap. Multiply the four gap counts
and sum over all edge assignments. ([oeis.org](https://oeis.org/A233332/a233332_5.pdf))

Conjecture: For every n ≥ 3 and every 1 ≤ k ≤ ⌊n/2⌋, A(n,k) is congruent
to n-2 modulo 2^(n-3). The congruence starts at row 3, as in A235804.
([oeis.org](https://oeis.org/A235804/internal))
-/

namespace OMA.S_oeis_a233332

open scoped BigOperators

def cornerGap (n k : ℕ) (e : Fin 4 → Fin (n - 1)) (i : Fin 4) : ℤ :=
  let angle : ℕ := if i.val % 2 = 0 then k else n - k
  (n : ℤ) - (angle : ℤ) + ((e (i - 1)).val : ℤ) - ((e i).val : ℤ)

noncomputable def gapCount (n : ℕ) (g : ℤ) : ℕ :=
  if g < 0 then 0
  else Nat.card {c : Composition g.toNat // ∀ b ∈ c.blocks, b < n}

noncomputable def A (n k : ℕ) : ℕ :=
  ∑ e : Fin 4 → Fin (n - 1), ∏ i : Fin 4, gapCount n (cornerGap n k e i)

theorem main : ∀ n k : ℕ, 3 ≤ n → 1 ≤ k → k ≤ n / 2 →
    Nat.ModEq (2 ^ (n - 3)) (A n k) (n - 2) := by
  sorry

end OMA.S_oeis_a233332
