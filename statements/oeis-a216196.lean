import Mathlib

/-!
# A216196: A diagonalized Sudoku torus.

Source: https://oeis.org/A216196
Credit: @bufoproover

The conjecture is that 27 is the maximum number of internal and external
diagonals in a Xoox-free completed Sudoku grid. The source gives a grid with
27 diagonals and a second grid with 45 diagonals and 36 Xoox patterns. ([oeis.org](https://oeis.org/A216196))

Rows are indexed from top to bottom and columns from left to right, both
from 0 through 8. The symbols 1 through 9 are encoded by 0 through 8.
In a completed grid each symbol occurs once in each row, column, and
standard aligned 3 × 3 box.

A counted diagonal is a pair of equal entries one step apart diagonally.
From each cell, look one row down and one column either right or left,
reducing both coordinates modulo 9. The pair is internal if neither
coordinate wraps, and external if either or both coordinates wrap.
Both slopes are counted, and each pair is counted only once.

A Xoox consists of two distinct rows and two distinct columns whose four
corner entries are x, o in one row and o, x in the other, with x and o
distinct. The rows and columns need not be adjacent. The maximum claim
requires that a Xoox-free completed grid attains 27 and that none exceeds it.
-/

namespace OMA.S_oeis_a216196

abbrev Grid := Fin 9 → Fin 9 → Fin 9

def boxIndex (b i : Fin 3) : Fin 9 :=
  ⟨3 * b.val + i.val, by
    have hb := b.isLt
    have hi := i.isLt
    omega⟩

def IsSudoku (g : Grid) : Prop :=
  (∀ r : Fin 9, Function.Injective (fun c : Fin 9 => g r c)) ∧
  (∀ c : Fin 9, Function.Injective (fun r : Fin 9 => g r c)) ∧
  (∀ br bc : Fin 3,
    Function.Injective (fun p : Fin 3 × Fin 3 =>
      g (boxIndex br p.1) (boxIndex bc p.2)))

def XooxFree (g : Grid) : Prop :=
  ¬ ∃ r s c d : Fin 9,
    r ≠ s ∧ c ≠ d ∧ g r c ≠ g r d ∧
    g r c = g s d ∧ g r d = g s c

def diagonalCount (g : Grid) : ℕ :=
  let cells : Finset (Fin 9 × Fin 9) := Finset.univ
  (cells.filter (fun p => g p.1 p.2 = g (p.1 + 1) (p.2 + 1))).card +
  (cells.filter (fun p => g p.1 p.2 = g (p.1 + 1) (p.2 + 8))).card

theorem main :
    IsGreatest {n : ℕ | ∃ g : Grid, IsSudoku g ∧ XooxFree g ∧ diagonalCount g = n}
      27 := by
  sorry

end OMA.S_oeis_a216196
