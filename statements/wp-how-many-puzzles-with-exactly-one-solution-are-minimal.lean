import Mathlib

/-!
# How many puzzles with exactly one solution are minimal?

Source: https://en.wikipedia.org/wiki/Glossary_of_Sudoku#Other_terminology
Credit: @scootermi

The problem (Wikipedia, Glossary of Sudoku, entry Minimal): a minimal sudoku, also called an
irreducible sudoku, is a sudoku from which no clue can be removed leaving it a proper sudoku,
and a proper sudoku is one with exactly one solution. The open question: how many standard
9x9 puzzles with exactly one solution are minimal? The exact count is unknown. Berthier
(arXiv:1111.4083) gives only a statistical estimate of about `3.1055e37`; this is data, not a
proved result, and it is not asserted below.

Modelling choices:
* Statement files cannot carry an answer placeholder, and the exact count is not known, so, as
  in the merged statement `aist-cap-set-dimension-8`, `main` records the best rigorous known
  bound: the number of minimal proper puzzles is at least `6670903752021072936960`, the number
  of valid 9x9 sudoku grids (Felgenhauer and Jarvis, 2005). Determining the exact count is not
  expressible without a conjectured value.
* Why the bound holds: for each valid grid `g`, the full puzzle of `g` (every cell a clue) is
  proper. Deleting clues one at a time while the puzzle stays proper must stop, and it ends at
  a minimal puzzle whose unique solution is `g`. Distinct grids give distinct puzzles, because
  a proper puzzle determines its solution. So there are at least as many minimal puzzles as
  valid grids.
* Puzzles are labelled: no symmetry (relabelling digits, transposing, permuting bands or
  rows, and so on) is quotiented out, so a puzzle and its images count separately.
* A puzzle is `Cell → Option Digit`, with `none` for a blank cell and `some d` for a clue.
  Cells are (row, column), both in `Fin 9`. Digits `0..8` represent the digits `1..9`.
* A puzzle is proper when exactly one valid grid agrees with all of its clues, and it is
  minimal when it is proper and deleting any single clue makes it not proper. This is
  equivalent to saying that deleting any nonempty set of clues makes it not proper, because
  removing more clues only adds solutions.
* The set of puzzles is finite (`Cell → Option Digit` over finite types), so `Set.ncard` is
  the true count and not the default value `0` for an infinite set.
-/

namespace OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal

/-- A cell of the board, as (row, column). -/
abbrev Cell := Fin 9 × Fin 9

/-- A digit; `0..8` represent the digits `1..9`. -/
abbrev Digit := Fin 9

/-- A completely filled board. -/
abbrev Grid := Cell → Digit

/-- A puzzle: `none` is a blank cell, `some d` is a clue. -/
abbrev Puzzle := Cell → Option Digit

/-- Two cells share a unit: same row, same column, or same 3x3 box. -/
def SameUnit (x y : Cell) : Prop :=
  x.1 = y.1 ∨ x.2 = y.2 ∨ (x.1.val / 3 = y.1.val / 3 ∧ x.2.val / 3 = y.2.val / 3)

/-- A valid sudoku grid: distinct cells in a common unit hold different digits. -/
def ValidGrid (g : Grid) : Prop :=
  ∀ x y, x ≠ y → SameUnit x y → g x ≠ g y

/-- The grid `g` is a solution of the puzzle `p`: it is valid and agrees with every clue. -/
def Solves (p : Puzzle) (g : Grid) : Prop :=
  ValidGrid g ∧ ∀ x d, p x = some d → g x = d

/-- A proper puzzle: exactly one solution. -/
def Proper (p : Puzzle) : Prop :=
  ∃! g, Solves p g

/-- The puzzle `p` with the clue in cell `x` deleted. -/
def removeClue (p : Puzzle) (x : Cell) : Puzzle :=
  Function.update p x none

/-- A minimal puzzle: proper, and deleting any single clue leaves it not proper. -/
def Minimal (p : Puzzle) : Prop :=
  Proper p ∧ ∀ x, p x ≠ none → ¬ Proper (removeClue p x)

/-- The best rigorous known bound on the number of minimal proper puzzles: at least the number
of valid grids, `6670903752021072936960`. The exact count is unknown. -/
theorem main : 6670903752021072936960 ≤ {p : Puzzle | Minimal p}.ncard := by
  sorry

end OMA.S_wp_how_many_puzzles_with_exactly_one_solution_are_minimal
