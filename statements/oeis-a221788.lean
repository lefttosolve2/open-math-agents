import Mathlib

/-!
# OEIS A221788: Number of 3 X n arrays of occupancy after each element moves to some horizontal or antidiagonal neighbor, without 2-loops or left turns

Source: https://oeis.org/A221788
Formalization: @VestigeClub

Entry A221788 (R. H. Hardin, Jan 24 2013), offset 1: Number of 3 X n arrays of occupancy after
each element moves to some horizontal or antidiagonal neighbor, without 2-loops or left turns.
(Row 3 of A221787.)

Formulas and conjectures in the entry (all stated below as one conjunction):
* Empirical: a(n) = 8*a(n-1) - 14*a(n-2) + 8*a(n-3) - a(n-4) for n>6.
* Conjectures from Colin Barker, Aug 10 2018:
  - G.f.: x^4*(5 - 16*x + 20*x^2) / ((1 - x)^2*(1 - 6*x + x^2)).
  - a(n) = (408 + sqrt(2)*((10041-7100*sqrt(2))*(3+2*sqrt(2))^n - (3-2*sqrt(2))^n*(10041+7100*sqrt(2))) - 72*(1+n)) / 32 for n>2.

Formalization notes:
* Offset 1 (data: 0, 0, 0, 5, 24, 142, 840, 4919, 28704, ...). The generating function `A` is
  `∑_{n ≥ 1} a(n) X^n` in `ℚ⟦X⟧`, with `0` as the coefficient of `X^0`.
* The cells of a `3 X n` array are pairs `(i, j) : Fin 3 × Fin n` (`Cell n`), where `i` is the row
  (numbered from top to bottom) and `j` is the column (numbered from left to right). Each cell
  initially holds one element, and a choice of moves is a function `m : Cell n → Cell n`.
* Each element moves to a horizontal neighbor `(0, +-1)` or antidiagonal neighbor `(-1, 1)`
  (up-right) or `(1, -1)` (down-left), staying inside the array (staying put is not allowed).
* No 2-loops: `∀ c, m (m c) ≠ c`.
* No left turns: for every cell `c`, the move `c → m c` followed by `m c → m (m c)` is not a
  counterclockwise turn by an angle strictly between 0 and 180 degrees as seen on the printed
  array (`0 < dr c (m c) * dc (m c) (m (m c)) - dc c (m c) * dr (m c) (m (m c))`).
* The occupancy array of `m` assigns to each cell `x` the count `occ m x = #{c | m c = x}`.
  `a n` is the number of distinct occupancy arrays `occ m` over all valid move maps `m`.
* The empirical recurrence is stated in `ℤ` for `n > 6`. The generating function is stated in
  `ℚ⟦X⟧` using the formal inverse of `(1 - X)^2 * (1 - 6*X + X^2)` (a unit since its constant term
  is `1`). The closed form is stated in `ℝ` for `n > 2` using `Real.sqrt`.
-/

namespace OMA.S_oeis_a221788

open PowerSeries

/-- The cells of a `3 X n` array: `(i, j)` has row `i` (top to bottom) and column `j` (left to right). -/
abbrev Cell (n : ℕ) := Fin 3 × Fin n

/-- The row offset from cell `c` to cell `d` (positive downwards). -/
def dr {n : ℕ} (c d : Cell n) : ℤ := (d.1 : ℤ) - c.1

/-- The column offset from cell `c` to cell `d` (positive to the right). -/
def dc {n : ℕ} (c d : Cell n) : ℤ := (d.2 : ℤ) - c.2

/-- `d` is a horizontal neighbor of `c`: offset `(0, 1)` or `(0, -1)`. -/
def IsHorizontalNbr {n : ℕ} (c d : Cell n) : Prop :=
  dr c d = 0 ∧ (dc c d = 1 ∨ dc c d = -1)

/-- `d` is an antidiagonal neighbor of `c`: offset `(-1, 1)` or `(1, -1)`. -/
def IsAntidiagonalNbr {n : ℕ} (c d : Cell n) : Prop :=
  (dr c d = -1 ∧ dc c d = 1) ∨ (dr c d = 1 ∧ dc c d = -1)

/-- The step `d → e` turns left (counterclockwise on the printed array) relative to `c → d`. -/
def LeftTurn {n : ℕ} (c d e : Cell n) : Prop :=
  0 < dr c d * dc d e - dc c d * dr d e

/-- A move map `m` is valid if every cell moves to a horizontal or antidiagonal neighbor, with no
2-loops and no move-in move-out left turns. -/
def Valid {n : ℕ} (m : Cell n → Cell n) : Prop :=
  (∀ c, IsHorizontalNbr c (m c) ∨ IsAntidiagonalNbr c (m c)) ∧
  (∀ c, m (m c) ≠ c) ∧
  (∀ c, ¬ LeftTurn c (m c) (m (m c)))

/-- The occupancy array of `m`: the number of elements that move to cell `x`. -/
def occ {n : ℕ} (m : Cell n → Cell n) (x : Cell n) : ℕ :=
  (Finset.univ.filter (fun c => m c = x)).card

/-- A221788(n): the number of distinct occupancy arrays over all valid move maps on `3 X n`. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun m : Cell n → Cell n => Valid m)).image occ).card

/-- The ordinary generating function `∑_{n ≥ 1} a(n) X^n`. -/
noncomputable def A : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℚ)

theorem main :
    (∀ n : ℕ, 6 < n → (a n : ℤ) = 8 * (a (n - 1) : ℤ) - 14 * (a (n - 2) : ℤ) +
      8 * (a (n - 3) : ℤ) - (a (n - 4) : ℤ)) ∧
    A = X ^ 4 * (5 - 16 * X + 20 * X ^ 2) * ((1 - X) ^ 2 * (1 - 6 * X + X ^ 2))⁻¹ ∧
    (∀ n : ℕ, 2 < n → (a n : ℝ) =
      (408 + Real.sqrt 2 * ((10041 - 7100 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) ^ n -
        (3 - 2 * Real.sqrt 2) ^ n * (10041 + 7100 * Real.sqrt 2)) - 72 * (1 + (n : ℝ))) / 32) := by
  sorry

end OMA.S_oeis_a221788
