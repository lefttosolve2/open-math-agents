import Mathlib

/-!
# A322048: Final elements in rows when A322050 is displayed as a triangle.

Source: https://oeis.org/A322048
Credit: @tomo3141592653 (restatement of the earlier statement by @vivanpoddar)

The sequence is defined through the knight's-move analog of the Ulam–Warburton cellular automaton
of A319018 (definition in the Comments of A319018):
* the cells are the squares of the square grid, each cell has 8 neighbors, the cells a knight's
  move away;
* in generation 1 a single cell is ON; cells that are ON stay ON forever;
* a cell is turned ON at generation `g + 1` if it has exactly one ON neighbor at generation `g`.

A319018(g) is the number of ON cells after `g` generations (A319018(0) = 0), A319019(g) =
A319018(g) - A319018(g - 1) is the number of cells added at generation `g`, A322050(g) =
A319019(g) / 8 (the structure has the symmetry of the square, so A319019(g) is a multiple of 8 for
`g ≥ 2`), and A322048(n) = A322050(2^n) for `n ≥ 1` (the last element of row `n` when A322050 is
written in rows of lengths 1, 2, 4, 8, …; formula line of the entry). The data begin
1, 5, 15, 35, 81, 173, 357, 725, …

The entry records the conjectures "a(n) = 2*a(n-1) + 11 for n >= 5; G.f. =
x*(6*x^4+2*x^2+2*x+1)/((1-x)*(1-2*x))". `main` is their conjunction. The generating function is
stated after multiplying by `(1-x)*(1-2x)`, with the coefficient of `x^0` equal to `0` (offset 1).

The earlier statement defined `a` by four data terms and the conjectured recurrence itself, which
made the generating function an identity that follows from the definition (VERIFY.md §3, "a sequence
defined by the very formula the statement claims to prove"). Here `a` is defined from the automaton.
-/

namespace OMA.S_oeis_a322048

/-- The 8 knight moves. -/
def knight : Finset (ℤ × ℤ) :=
  {(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)}

/-- The number of ON neighbors (cells a knight's move away that lie in `S`) of the cell `c`. -/
def onNeighbors (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ) : ℕ :=
  (knight.filter (fun v => c + v ∈ S)).card

/-- One generation: every OFF cell with exactly one ON neighbor turns ON. A cell with an ON
neighbor lies a knight's move away from a cell of `S`, so the candidates are the neighbors of `S`. -/
def step (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  S ∪ ((S.biUnion (fun s => knight.image (fun v => s + v))).filter
    (fun c => c ∉ S ∧ onNeighbors S c = 1))

/-- The ON cells after `g` generations: none after 0, the single cell `(0, 0)` after 1. -/
def on : ℕ → Finset (ℤ × ℤ)
  | 0 => ∅
  | 1 => {(0, 0)}
  | g + 2 => step (on (g + 1))

/-- A319018: the number of ON cells after `g` generations. -/
def A319018 (g : ℕ) : ℕ := (on g).card

/-- A319019: the number of cells added at generation `g` (first differences of A319018). -/
def A319019 (g : ℕ) : ℕ := A319018 g - A319018 (g - 1)

/-- A322050: A319019 divided by 8. -/
def A322050 (g : ℕ) : ℕ := A319019 g / 8

/-- A322048 (offset 1): `a n = A322050 (2 ^ n)` for `n ≥ 1`, and `a 0 = 0`. -/
def a (n : ℕ) : ℕ := if n = 0 then 0 else A322050 (2 ^ n)

open PowerSeries in
/-- The two conjectures of A322048: `a(n) = 2 a(n-1) + 11` for `n ≥ 5`, and the generating function
`x(6x^4 + 2x^2 + 2x + 1)/((1-x)(1-2x))`. -/
theorem main :
    (∀ n : ℕ, 5 ≤ n → (a n : ℤ) = 2 * a (n - 1) + 11) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 - 2 * X)) =
      X * (6 * X ^ 4 + 2 * X ^ 2 + 2 * X + 1) := by
  sorry

end OMA.S_oeis_a322048
