import Mathlib

/-!
# A372224: The size of the smallest critical set of hints needed to uniquely solve a generalized n X n Sudoku board.

Source: https://oeis.org/A372224
Credit: @ssepic

The conjecture (formula section): "When n is prime, a(n) is conjectured to equal A002620(n)."
(Comment: "When n is prime, a(n) is the size of smallest critical set of an n X n Latin square,
which is conjectured to equal A002620(n).") Here `A002620(n) = floor(n^2/4)`.

Definitions from the entry:
* The generalized `n X n` Sudoku board has `n` rows, `n` columns and `n` lengthwise rectangular
  subgrids of dimensions `A033676(n) X A033677(n)`, where `A033676(n)` is the largest divisor of
  `n` that is `<= sqrt(n)` and `A033677(n) = n / A033676(n)` is the smallest divisor `>= sqrt(n)`.
  Every row, every column and every subgrid must contain the digits `1..n` (here `0..n-1`, as
  `Fin n`). So a solution is a map `L : Fin n → Fin n → Fin n` that is injective on every row,
  every column and every subgrid; the subgrid of cell `(r, c)` is `(r / p, c / q)` with
  `p = A033676(n)` rows and `q = A033677(n)` columns.
* A "critical set" is a collection of hints that uniquely determines a solution, but such that
  removing any hint no longer does so. A hint is a cell together with its digit; a set of hints
  is a finite set of triples `(row, column, digit)`, and a solution is compatible with it when
  it has the given digit in each hinted cell.
* `a(n)` is the least size of a critical set. (For `n ≥ 1` critical sets exist, e.g. a minimal
  uniquely determining subset of the cells of any solution, so the infimum is attained.)

For prime `n` we have `A033676(n) = 1`, so the subgrids are the rows and the solutions are exactly
the `n X n` Latin squares, as the comment says.
-/

namespace OMA.S_oeis_a372224

/-- `A033676(n)`: the largest divisor `d` of `n` with `d * d ≤ n` (the number of rows of a
subgrid). -/
def boxRows (n : ℕ) : ℕ := (n.divisors.filter (fun d => d * d ≤ n)).sup id

/-- `A033677(n) = n / A033676(n)`: the number of columns of a subgrid. -/
def boxCols (n : ℕ) : ℕ := n / boxRows n

/-- A solution of the generalized `n X n` Sudoku: no digit repeats in a row, a column or a
subgrid. -/
def IsSolution (n : ℕ) (L : Fin n → Fin n → Fin n) : Prop :=
  (∀ r c c' : Fin n, L r c = L r c' → c = c') ∧
  (∀ c r r' : Fin n, L r c = L r' c → r = r') ∧
  (∀ r c r' c' : Fin n, (r : ℕ) / boxRows n = (r' : ℕ) / boxRows n →
    (c : ℕ) / boxCols n = (c' : ℕ) / boxCols n → L r c = L r' c' → r = r' ∧ c = c')

/-- A solution `L` is compatible with the hints `H` (triples `(row, column, digit)`). -/
def Fits (n : ℕ) (H : Finset (Fin n × Fin n × Fin n)) (L : Fin n → Fin n → Fin n) : Prop :=
  ∀ h ∈ H, L h.1 h.2.1 = h.2.2

/-- The hints `H` uniquely determine a solution. -/
def Determines (n : ℕ) (H : Finset (Fin n × Fin n × Fin n)) : Prop :=
  ∃! L : Fin n → Fin n → Fin n, IsSolution n L ∧ Fits n H L

/-- A critical set: it uniquely determines a solution, and removing any hint no longer does. -/
def IsCritical (n : ℕ) (H : Finset (Fin n × Fin n × Fin n)) : Prop :=
  Determines n H ∧ ∀ h ∈ H, ¬ Determines n (H.erase h)

/-- `a(n)`: the size of the smallest critical set. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ H : Finset (Fin n × Fin n × Fin n), IsCritical n H ∧ H.card = m}

/-- For prime `n`, `a(n) = A002620(n) = floor(n^2/4)`. -/
theorem main : ∀ n : ℕ, n.Prime → a n = n ^ 2 / 4 := by
  sorry

end OMA.S_oeis_a372224
