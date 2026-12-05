import Mathlib

/-!
# A322048: final elements in rows of A322050 (knight-move Ulam–Warburton automaton)

Source: https://oeis.org/A322048 (automaton: https://oeis.org/A319018, https://oeis.org/A319019)
Credit: @jakobbb (restating an earlier file by @vivanpoddar)

The automaton of A319018 lives on the cells of `ℤ²`, each with the 8 knight-move neighbours. In
generation 1 a single cell is ON; a cell is turned ON in generation `g + 1` if it has exactly one ON
neighbour in generation `g`, and ON cells stay ON. A319019(g) is the number of cells turned ON in
generation `g`, A322050(g) = A319019(g) / 8 for `g > 1` (one 45° sector), and
A322048(n) = A322050(2^n), i.e. `a(n) = A319019(2^n) / 8`.

A direct simulation of this automaton reproduces A319019 and the DATA
`1, 5, 15, 35, 81, 173, 357, 725, 1461` of A322048 for `n ≤ 9`, with `A319019(2^n)` divisible by 8.

Conjecture (FORMULA section, unattributed): `a(n) = 2 a(n-1) + 11` for `n ≥ 5`. It is stated here
for the generation counts themselves, `A319019(2^n) = 2 A319019(2^(n-1)) + 88`, which avoids the
division by 8.
-/

namespace OMA.S_oeis_a322048

/-- The 8 knight-move neighbours of a cell. -/
def neighbours (c : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {d | ({|d.1 - c.1|, |d.2 - c.2|} : Finset ℤ) = {1, 2}}

/-- The ON cells after generation `g` (none before generation 1). -/
def on : ℕ → Set (ℤ × ℤ)
  | 0 => ∅
  | 1 => {(0, 0)}
  | g + 2 => on (g + 1) ∪ {c | (neighbours c ∩ on (g + 1)).ncard = 1}

/-- A319019(g): the number of cells turned ON in generation `g`. -/
noncomputable def newCells (g : ℕ) : ℕ :=
  (on g \ on (g - 1)).ncard

/-- A322048(n) = A319019(2^n) / 8. -/
noncomputable def a (n : ℕ) : ℕ := newCells (2 ^ n) / 8

theorem main : ∀ n : ℕ, 5 ≤ n →
    newCells (2 ^ n) = 2 * newCells (2 ^ (n - 1)) + 88 := by
  sorry

end OMA.S_oeis_a322048
