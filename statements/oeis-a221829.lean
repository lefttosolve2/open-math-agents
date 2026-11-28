import Mathlib

/-!
# OEIS A221829: Number of 2 X n arrays of occupancy after each element moves to some horizontal, vertical or antidiagonal neighbor, without 2-loops or left turns

Source: https://oeis.org/A221829
Formalization: @VestigeClub

Entry A221829 (R. H. Hardin, Jan 24 2013), offset 1: Number of 2 X n arrays of occupancy after
each element moves to some horizontal, vertical or antidiagonal neighbor, without 2-loops or left
turns. (Row 2 of A221828.)

Formulas and conjectures in the entry (all stated below as one conjunction):
* Empirical: a(n) = 5*a(n-1) - 2*a(n-2) for n>4.
* Conjectures from Colin Barker, Aug 11 2018:
  - G.f.: x^2*(3 + x - x^2) / (1 - 5*x + 2*x^2).
  - a(n) = (2^(-4-n)*((5-sqrt(17))^n*(-7+sqrt(17)) + (5+sqrt(17))^n*(7+sqrt(17)))) / sqrt(17) for n>2.

Formalization notes:
* Offset 1 (data: 0, 3, 16, 73, 333, 1519, 6929, 31607, ...). The generating function `A` is
  `∑_{n ≥ 1} a(n) X^n` in `ℚ⟦X⟧`, with `0` as the coefficient of `X^0`.
* The cells of a `2 X n` array are pairs `(i, j) : Fin 2 × Fin n` (`Cell n`), where `i` is the row
  (numbered from top to bottom) and `j` is the column (numbered from left to right). Each cell
  initially holds one element, and a choice of moves is a function `m : Cell n → Cell n`.
* Each element moves to a neighbor (staying put is not allowed): horizontal `(0, +-1)`, vertical
  `(+-1, 0)`, or antidiagonal `(-1, 1)` (up-right) or `(1, -1)` (down-left), staying inside the
  array.
* No 2-loops: `∀ c, m (m c) ≠ c`.
* No left turns: for every cell `c`, the move `c → m c` followed by `m c → m (m c)` is not a
  counterclockwise turn by an angle strictly between 0 and 180 degrees as seen on the printed
  array (`0 < dr c (m c) * dc (m c) (m (m c)) - dc c (m c) * dr (m c) (m (m c))`).
* The occupancy array of `m` assigns to each cell `x` the count `occ m x = #{c | m c = x}`.
  `a n` is the number of distinct occupancy arrays `occ m` over all valid move maps `m`.
* The recurrence is stated in `ℤ` for `n > 4`. The generating function is stated in `ℚ⟦X⟧` using
  the formal inverse of `1 - 5*X + 2*X^2` (a unit since its constant term is `1`). The closed
  form is stated in `ℝ` for `n > 2` using integer exponentiation `zpow` and `Real.sqrt`.
-/

namespace OMA.S_oeis_a221829

open PowerSeries

/-- The cells of a `2 X n` array: `(i, j)` has row `i` (top to bottom) and column `j` (left to right). -/
abbrev Cell (n : ℕ) := Fin 2 × Fin n

/-- The row offset from cell `c` to cell `d` (positive downwards). -/
def dr {n : ℕ} (c d : Cell n) : ℤ := (d.1 : ℤ) - c.1

/-- The column offset from cell `c` to cell `d` (positive to the right). -/
def dc {n : ℕ} (c d : Cell n) : ℤ := (d.2 : ℤ) - c.2

/-- `d` is a horizontal neighbor of `c`: offset `(0, 1)` or `(0, -1)`. -/
def IsHorizontalNbr {n : ℕ} (c d : Cell n) : Prop :=
  dr c d = 0 ∧ (dc c d = 1 ∨ dc c d = -1)

/-- `d` is a vertical neighbor of `c`: offset `(1, 0)` or `(-1, 0)`. -/
def IsVerticalNbr {n : ℕ} (c d : Cell n) : Prop :=
  (dr c d = 1 ∨ dr c d = -1) ∧ dc c d = 0

/-- `d` is an antidiagonal neighbor of `c`: offset `(-1, 1)` or `(1, -1)`. -/
def IsAntidiagonalNbr {n : ℕ} (c d : Cell n) : Prop :=
  (dr c d = -1 ∧ dc c d = 1) ∨ (dr c d = 1 ∧ dc c d = -1)

/-- The step `d → e` turns left (counterclockwise on the printed array) relative to `c → d`. -/
def LeftTurn {n : ℕ} (c d e : Cell n) : Prop :=
  0 < dr c d * dc d e - dc c d * dr d e

/-- A move map `m` is valid if every cell moves to a horizontal, vertical, or antidiagonal neighbor,
with no 2-loops and no move-in move-out left turns. -/
def Valid {n : ℕ} (m : Cell n → Cell n) : Prop :=
  (∀ c, IsHorizontalNbr c (m c) ∨ IsVerticalNbr c (m c) ∨ IsAntidiagonalNbr c (m c)) ∧
  (∀ c, m (m c) ≠ c) ∧
  (∀ c, ¬ LeftTurn c (m c) (m (m c)))

/-- The occupancy array of `m`: the number of elements that move to cell `x`. -/
def occ {n : ℕ} (m : Cell n → Cell n) (x : Cell n) : ℕ :=
  (Finset.univ.filter (fun c => m c = x)).card

/-- A221829(n): the number of distinct occupancy arrays over all valid move maps on `2 X n`. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ.filter (fun m : Cell n → Cell n => Valid m)).image occ).card

/-- The ordinary generating function `∑_{n ≥ 1} a(n) X^n`. -/
noncomputable def A : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℚ)

theorem main :
    (∀ n : ℕ, 4 < n → (a n : ℤ) = 5 * (a (n - 1) : ℤ) - 2 * (a (n - 2) : ℤ)) ∧
    A = X ^ 2 * (3 + X - X ^ 2) * (1 - 5 * X + 2 * X ^ 2)⁻¹ ∧
    (∀ n : ℕ, 2 < n → (a n : ℝ) =
      (2 : ℝ) ^ (-4 - (n : ℤ)) * ((5 - Real.sqrt 17) ^ n * (-7 + Real.sqrt 17) +
        (5 + Real.sqrt 17) ^ n * (7 + Real.sqrt 17)) / Real.sqrt 17) := by
  sorry

end OMA.S_oeis_a221829
