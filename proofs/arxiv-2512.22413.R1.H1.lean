import OMAReductions.R_arxiv_2512_22413_R1
import Mathlib

/-!
Step `arxiv-2512.22413.R1.H1`.

Sierpinski's hypothesis restricted to `2 ≤ n ≤ 60`. For every pair `(n, i)` an explicit
`j ≤ n` with `n * (n - i) + j` prime is tabulated in `tbl`; each row is certified by one
`decide` call, which only evaluates literal arithmetic and literal primality tests.
-/

namespace OMA.SierpinskiFin

/-- For each `n`, the witnesses `j` for `i = 1, ..., n` (index `i - 1`). -/
def tbl : ℕ → List ℕ
  | 2 => [1, 2]
  | 3 => [1, 2, 2]
  | 4 => [1, 3, 1, 2]
  | 5 => [3, 2, 1, 2, 2]
  | 6 => [1, 5, 1, 1, 1, 2]
  | 7 => [1, 2, 1, 2, 3, 4, 2]
  | 8 => [3, 5, 1, 5, 5, 1, 3, 2]
  | 9 => [1, 4, 5, 2, 1, 2, 1, 2, 2]
  | 10 => [7, 3, 1, 1, 3, 1, 1, 3, 1, 2]
  | 11 => [3, 2, 1, 2, 1, 4, 3, 4, 1, 2, 2]
  | 12 => [5, 7, 1, 1, 5, 1, 1, 5, 1, 5, 1, 2]
  | 13 => [1, 6, 1, 10, 3, 6, 1, 2, 1, 2, 3, 4, 2]
  | 14 => [9, 5, 3, 9, 1, 1, 3, 5, 1, 3, 1, 1, 3, 2]
  | 15 => [1, 2, 1, 2, 1, 2, 7, 2, 7, 4, 1, 2, 1, 2, 2]
  | 16 => [1, 3, 3, 1, 3, 3, 5, 3, 1, 1, 3, 3, 5, 5, 1, 2]
  | 17 => [5, 2, 1, 2, 7, 4, 3, 4, 1, 8, 1, 4, 3, 2, 3, 2, 2]
  | 18 => [1, 5, 1, 5, 5, 7, 1, 1, 1, 5, 1, 1, 7, 1, 5, 1, 1, 2]
  | 19 => [5, 8, 3, 8, 3, 4, 1, 2, 1, 2, 5, 4, 13, 2, 3, 2, 3, 4, 2]
  | 20 => [3, 7, 7, 11, 7, 1, 3, 1, 3, 11, 1, 3, 9, 7, 1, 3, 1, 1, 3, 2]
  | 21 => [1, 2, 1, 2, 1, 2, 13, 4, 5, 2, 1, 2, 5, 2, 1, 2, 5, 4, 1, 2, 2]
  | 22 => [1, 3, 1, 1, 5, 1, 1, 3, 7, 5, 9, 3, 1, 3, 3, 5, 3, 1, 1, 3, 1, 2]
  | 23 => [3, 4, 1, 2, 5, 6, 5, 2, 9, 8, 1, 4, 3, 4, 7, 2, 1, 12, 5, 2, 1, 6, 2]
  | 24 => [5, 13, 5, 7, 1, 1, 1, 5, 7, 1, 1, 5, 5, 1, 7, 1, 5, 5, 7, 1, 1, 5, 5, 2]
  | 25 => [1, 2, 7, 16, 3, 4, 7, 6, 1, 4, 3, 6, 7, 2, 1, 2, 11, 4, 1, 2, 1, 4, 3, 4, 2]
  | 26 => [3, 7, 1, 5, 1, 1, 5, 11, 1, 3, 7, 3, 9, 1, 7, 3, 5, 3, 9, 1, 1, 3, 1, 1, 3, 2]
  | 27 => [7, 2, 5, 10, 5, 2, 1, 8, 1, 2, 1, 4, 1, 2, 7, 10, 1, 8, 7, 2, 1, 2, 1, 2, 5, 2, 2]
  | 28 => [1, 5, 1, 1, 3, 1, 5, 3, 9, 5, 3, 1, 1, 5, 3, 1, 3, 1, 5, 3, 1, 5, 9, 1, 5, 3, 1, 2]
  | 29 => [9, 4, 3, 2, 5, 6, 3, 4, 7, 6, 1, 6, 3, 4, 3, 2, 1, 12, 3, 2, 1, 8, 5, 4, 11, 2, 1, 2, 2]
  | 30 => [7, 13, 1, 7, 1, 7, 1, 1, 1, 1, 1, 1, 11, 7, 7, 1, 7, 7, 1, 7, 1, 1, 1, 1, 1, 7, 7, 1, 1, 2]
  | 31 => [7, 8, 9, 2, 3, 12, 7, 6, 1, 2, 11, 4, 5, 14, 3, 2, 5, 6, 1, 6, 1, 2, 3, 6, 5, 2, 3, 4, 5, 6, 2]
  | 32 => [5, 7, 1, 11, 13, 7, 9, 1, 3, 5, 1, 1, 5, 1, 3, 9, 7, 1, 3, 5, 1, 11, 5, 1, 3, 1, 3, 3, 1, 3, 5, 2]
  | 33 => [5, 8, 1, 10, 5, 16, 1, 2, 5, 2, 1, 8, 1, 4, 5, 2, 13, 4, 1, 2, 1, 4, 1, 10, 5, 2, 1, 2, 5, 2, 1, 4, 2]
  | 34 => [1, 3, 7, 1, 5, 1, 1, 3, 3, 5, 5, 3, 5, 3, 1, 1, 9, 3, 11, 3, 1, 1, 5, 7, 1, 5, 1, 7, 3, 1, 1, 3, 3, 2]
  | 35 => [3, 8, 3, 2, 1, 4, 3, 2, 1, 2, 13, 4, 3, 4, 1, 8, 1, 4, 3, 16, 1, 2, 1, 4, 3, 2, 1, 6, 1, 4, 9, 2, 1, 2, 2]
  | 36 => [17, 5, 5, 1, 1, 7, 5, 1, 5, 1, 7, 13, 1, 5, 1, 7, 7, 5, 1, 1, 1, 5, 11, 1, 1, 7, 7, 5, 5, 7, 1, 5, 1, 1, 1, 2]
  | 37 => [29, 2, 1, 2, 3, 4, 7, 14, 3, 10, 5, 4, 19, 2, 7, 10, 3, 6, 7, 2, 1, 2, 3, 6, 5, 2, 3, 4, 11, 4, 1, 6, 1, 2, 5, 4, 2]
  | 38 => [3, 5, 31, 5, 5, 1, 3, 11, 1, 5, 5, 3, 3, 7, 3, 3, 11, 1, 5, 7, 1, 5, 1, 9, 5, 1, 1, 3, 5, 3, 3, 1, 1, 5, 13, 3, 3, 2]
  | 39 => [1, 4, 5, 2, 1, 2, 1, 4, 1, 20, 1, 8, 5, 2, 1, 10, 1, 2, 7, 2, 7, 10, 7, 2, 1, 2, 11, 2, 7, 2, 1, 4, 5, 2, 1, 10, 1, 2, 2]
  | 40 => [7, 3, 1, 7, 9, 1, 1, 3, 9, 1, 3, 3, 7, 9, 9, 7, 9, 1, 13, 9, 1, 7, 3, 1, 1, 3, 1, 7, 3, 1, 7, 11, 1, 1, 11, 3, 7, 3, 1, 2]
  | 41 => [17, 2, 1, 6, 5, 4, 5, 8, 7, 6, 1, 4, 3, 2, 3, 6, 7, 4, 5, 2, 1, 8, 1, 4, 3, 2, 3, 8, 7, 6, 9, 4, 3, 6, 5, 6, 3, 4, 1, 2, 2]
  | 42 => [1, 13, 19, 1, 5, 11, 1, 1, 13, 17, 1, 17, 5, 5, 17, 1, 1, 1, 1, 5, 1, 13, 11, 1, 5, 1, 1, 5, 1, 5, 1, 1, 1, 1, 13, 5, 1, 5, 1, 5, 1, 2]
  | 43 => [5, 14, 1, 16, 3, 6, 1, 6, 9, 4, 5, 28, 1, 2, 9, 2, 5, 12, 1, 2, 1, 4, 3, 4, 13, 2, 3, 2, 5, 4, 5, 6, 1, 2, 3, 6, 5, 8, 1, 2, 3, 4, 2]
  | 44 => [9, 13, 7, 17, 5, 21, 9, 13, 3, 3, 1, 1, 3, 1, 1, 5, 5, 7, 3, 5, 1, 3, 5, 1, 3, 5, 3, 5, 1, 1, 5, 13, 3, 3, 1, 1, 3, 5, 3, 3, 5, 1, 3, 2]
  | 45 => [7, 14, 11, 2, 1, 4, 11, 2, 1, 4, 1, 2, 7, 4, 11, 2, 17, 2, 1, 4, 7, 4, 1, 2, 7, 2, 1, 4, 7, 2, 1, 2, 1, 4, 7, 4, 7, 2, 1, 2, 1, 2, 7, 2, 2]
  | 46 => [11, 3, 1, 1, 3, 7, 7, 5, 7, 1, 3, 3, 5, 9, 1, 1, 27, 1, 7, 5, 1, 5, 3, 1, 1, 9, 3, 1, 5, 3, 1, 3, 1, 5, 3, 1, 5, 5, 9, 1, 3, 7, 1, 5, 1, 2]
  | 47 => [17, 14, 1, 6, 5, 4, 9, 14, 1, 2, 1, 12, 3, 2, 7, 2, 13, 4, 3, 8, 1, 6, 1, 6, 5, 4, 1, 14, 7, 10, 5, 4, 1, 2, 5, 4, 9, 8, 3, 2, 1, 4, 3, 8, 3, 6, 2]
  | 48 => [11, 5, 1, 1, 5, 1, 5, 11, 1, 7, 1, 5, 13, 5, 13, 7, 1, 7, 7, 17, 1, 1, 1, 1, 5, 5, 1, 7, 7, 13, 5, 1, 7, 1, 7, 1, 13, 7, 1, 5, 1, 5, 1, 1, 5, 1, 5, 2]
  | 49 => [5, 6, 13, 2, 5, 4, 5, 2, 13, 2, 5, 10, 13, 6, 1, 2, 3, 4, 1, 2, 1, 4, 3, 4, 5, 2, 9, 2, 3, 6, 1, 6, 3, 4, 5, 4, 5, 2, 1, 2, 5, 4, 13, 6, 1, 2, 3, 4, 2]
  | 50 => [9, 11, 1, 9, 1, 3, 3, 11, 3, 3, 1, 1, 11, 1, 3, 9, 7, 1, 3, 11, 1, 9, 11, 1, 9, 1, 1, 3, 1, 9, 3, 7, 3, 9, 1, 1, 3, 1, 7, 3, 7, 1, 3, 7, 1, 11, 1, 1, 3, 2]
  | 51 => [1, 4, 11, 2, 1, 2, 7, 10, 1, 8, 13, 4, 11, 2, 11, 2, 7, 10, 5, 2, 1, 2, 1, 4, 1, 2, 5, 8, 1, 16, 1, 2, 1, 10, 5, 4, 5, 10, 1, 2, 11, 2, 1, 2, 1, 2, 7, 4, 1, 2, 2]
  | 52 => [5, 9, 1, 7, 3, 1, 1, 5, 1, 19, 5, 1, 1, 3, 7, 1, 3, 9, 5, 3, 1, 7, 3, 3, 5, 9, 1, 1, 5, 7, 1, 9, 3, 1, 3, 7, 7, 5, 1, 7, 5, 1, 11, 3, 3, 1, 3, 3, 1, 3, 1, 2]
  | 53 => [11, 4, 7, 12, 5, 12, 3, 4, 1, 2, 11, 6, 9, 2, 3, 12, 5, 6, 9, 4, 1, 14, 7, 6, 3, 2, 3, 2, 5, 4, 5, 4, 1, 2, 13, 6, 5, 2, 1, 2, 5, 4, 11, 2, 7, 2, 13, 4, 11, 4, 1, 6, 2]
  | 54 => [17, 11, 13, 7, 1, 1, 1, 19, 7, 1, 11, 1, 7, 1, 5, 1, 1, 5, 11, 11, 1, 5, 19, 1, 1, 11, 1, 5, 11, 1, 7, 5, 17, 7, 5, 5, 1, 13, 1, 1, 7, 5, 5, 1, 1, 1, 1, 7, 1, 7, 1, 1, 5, 2]
  | 55 => [1, 2, 1, 14, 3, 4, 7, 6, 1, 2, 3, 6, 1, 12, 3, 8, 9, 4, 7, 6, 1, 8, 17, 4, 7, 2, 3, 2, 3, 6, 1, 12, 3, 8, 3, 4, 1, 2, 1, 2, 3, 4, 1, 2, 7, 4, 3, 4, 1, 2, 3, 2, 3, 4, 2]
  | 56 => [3, 13, 1, 5, 1, 1, 5, 1, 1, 3, 1, 3, 3, 5, 1, 3, 19, 1, 9, 1, 13, 3, 13, 9, 5, 13, 3, 3, 11, 3, 9, 17, 1, 5, 5, 3, 5, 1, 1, 11, 13, 3, 5, 1, 1, 3, 5, 1, 5, 1, 1, 3, 5, 1, 3, 2]
  | 57 => [11, 2, 1, 2, 5, 2, 1, 4, 5, 4, 11, 14, 13, 8, 5, 2, 1, 14, 13, 2, 1, 2, 11, 8, 7, 10, 11, 4, 1, 4, 1, 2, 5, 8, 5, 4, 11, 4, 5, 2, 7, 2, 11, 2, 7, 4, 1, 8, 1, 2, 5, 8, 1, 2, 13, 2, 2]
  | 58 => [1, 3, 1, 5, 5, 3, 5, 3, 1, 5, 3, 3, 7, 5, 9, 1, 3, 13, 5, 3, 7, 1, 9, 1, 17, 5, 3, 1, 11, 3, 1, 3, 1, 7, 27, 1, 5, 3, 1, 5, 5, 1, 7, 9, 3, 5, 3, 7, 1, 3, 3, 1, 3, 1, 5, 11, 1, 2]
  | 59 => [11, 8, 3, 6, 1, 10, 11, 2, 3, 6, 1, 4, 5, 2, 13, 2, 25, 4, 11, 8, 1, 20, 5, 4, 5, 2, 1, 2, 7, 10, 5, 4, 9, 6, 7, 4, 3, 10, 1, 2, 1, 6, 3, 2, 1, 2, 1, 4, 3, 10, 7, 6, 5, 12, 3, 2, 9, 2, 2]
  | 60 => [1, 11, 13, 1, 1, 11, 1, 1, 1, 1, 13, 7, 13, 7, 7, 7, 11, 1, 7, 11, 1, 1, 1, 1, 11, 13, 7, 11, 1, 1, 1, 13, 1, 7, 11, 7, 1, 1, 17, 1, 11, 7, 1, 7, 7, 13, 7, 7, 1, 1, 1, 7, 1, 7, 7, 1, 1, 7, 1, 2]
  | _ => [2]

/-- The witness for the pair `(n, i)`. -/
def wj (n i : ℕ) : ℕ := (tbl n).getD (i - 1) 2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c2 : ∀ i ∈ Finset.Icc 1 2,
    1 ≤ wj 2 i ∧ wj 2 i ≤ 2 ∧ (2 * (2 - i) + wj 2 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c3 : ∀ i ∈ Finset.Icc 1 3,
    1 ≤ wj 3 i ∧ wj 3 i ≤ 3 ∧ (3 * (3 - i) + wj 3 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c4 : ∀ i ∈ Finset.Icc 1 4,
    1 ≤ wj 4 i ∧ wj 4 i ≤ 4 ∧ (4 * (4 - i) + wj 4 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c5 : ∀ i ∈ Finset.Icc 1 5,
    1 ≤ wj 5 i ∧ wj 5 i ≤ 5 ∧ (5 * (5 - i) + wj 5 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c6 : ∀ i ∈ Finset.Icc 1 6,
    1 ≤ wj 6 i ∧ wj 6 i ≤ 6 ∧ (6 * (6 - i) + wj 6 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c7 : ∀ i ∈ Finset.Icc 1 7,
    1 ≤ wj 7 i ∧ wj 7 i ≤ 7 ∧ (7 * (7 - i) + wj 7 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c8 : ∀ i ∈ Finset.Icc 1 8,
    1 ≤ wj 8 i ∧ wj 8 i ≤ 8 ∧ (8 * (8 - i) + wj 8 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c9 : ∀ i ∈ Finset.Icc 1 9,
    1 ≤ wj 9 i ∧ wj 9 i ≤ 9 ∧ (9 * (9 - i) + wj 9 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c10 : ∀ i ∈ Finset.Icc 1 10,
    1 ≤ wj 10 i ∧ wj 10 i ≤ 10 ∧ (10 * (10 - i) + wj 10 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c11 : ∀ i ∈ Finset.Icc 1 11,
    1 ≤ wj 11 i ∧ wj 11 i ≤ 11 ∧ (11 * (11 - i) + wj 11 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c12 : ∀ i ∈ Finset.Icc 1 12,
    1 ≤ wj 12 i ∧ wj 12 i ≤ 12 ∧ (12 * (12 - i) + wj 12 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c13 : ∀ i ∈ Finset.Icc 1 13,
    1 ≤ wj 13 i ∧ wj 13 i ≤ 13 ∧ (13 * (13 - i) + wj 13 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c14 : ∀ i ∈ Finset.Icc 1 14,
    1 ≤ wj 14 i ∧ wj 14 i ≤ 14 ∧ (14 * (14 - i) + wj 14 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c15 : ∀ i ∈ Finset.Icc 1 15,
    1 ≤ wj 15 i ∧ wj 15 i ≤ 15 ∧ (15 * (15 - i) + wj 15 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c16 : ∀ i ∈ Finset.Icc 1 16,
    1 ≤ wj 16 i ∧ wj 16 i ≤ 16 ∧ (16 * (16 - i) + wj 16 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c17 : ∀ i ∈ Finset.Icc 1 17,
    1 ≤ wj 17 i ∧ wj 17 i ≤ 17 ∧ (17 * (17 - i) + wj 17 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c18 : ∀ i ∈ Finset.Icc 1 18,
    1 ≤ wj 18 i ∧ wj 18 i ≤ 18 ∧ (18 * (18 - i) + wj 18 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c19 : ∀ i ∈ Finset.Icc 1 19,
    1 ≤ wj 19 i ∧ wj 19 i ≤ 19 ∧ (19 * (19 - i) + wj 19 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c20 : ∀ i ∈ Finset.Icc 1 20,
    1 ≤ wj 20 i ∧ wj 20 i ≤ 20 ∧ (20 * (20 - i) + wj 20 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c21 : ∀ i ∈ Finset.Icc 1 21,
    1 ≤ wj 21 i ∧ wj 21 i ≤ 21 ∧ (21 * (21 - i) + wj 21 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c22 : ∀ i ∈ Finset.Icc 1 22,
    1 ≤ wj 22 i ∧ wj 22 i ≤ 22 ∧ (22 * (22 - i) + wj 22 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c23 : ∀ i ∈ Finset.Icc 1 23,
    1 ≤ wj 23 i ∧ wj 23 i ≤ 23 ∧ (23 * (23 - i) + wj 23 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c24 : ∀ i ∈ Finset.Icc 1 24,
    1 ≤ wj 24 i ∧ wj 24 i ≤ 24 ∧ (24 * (24 - i) + wj 24 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c25 : ∀ i ∈ Finset.Icc 1 25,
    1 ≤ wj 25 i ∧ wj 25 i ≤ 25 ∧ (25 * (25 - i) + wj 25 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c26 : ∀ i ∈ Finset.Icc 1 26,
    1 ≤ wj 26 i ∧ wj 26 i ≤ 26 ∧ (26 * (26 - i) + wj 26 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c27 : ∀ i ∈ Finset.Icc 1 27,
    1 ≤ wj 27 i ∧ wj 27 i ≤ 27 ∧ (27 * (27 - i) + wj 27 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c28 : ∀ i ∈ Finset.Icc 1 28,
    1 ≤ wj 28 i ∧ wj 28 i ≤ 28 ∧ (28 * (28 - i) + wj 28 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c29 : ∀ i ∈ Finset.Icc 1 29,
    1 ≤ wj 29 i ∧ wj 29 i ≤ 29 ∧ (29 * (29 - i) + wj 29 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c30 : ∀ i ∈ Finset.Icc 1 30,
    1 ≤ wj 30 i ∧ wj 30 i ≤ 30 ∧ (30 * (30 - i) + wj 30 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c31 : ∀ i ∈ Finset.Icc 1 31,
    1 ≤ wj 31 i ∧ wj 31 i ≤ 31 ∧ (31 * (31 - i) + wj 31 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c32 : ∀ i ∈ Finset.Icc 1 32,
    1 ≤ wj 32 i ∧ wj 32 i ≤ 32 ∧ (32 * (32 - i) + wj 32 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c33 : ∀ i ∈ Finset.Icc 1 33,
    1 ≤ wj 33 i ∧ wj 33 i ≤ 33 ∧ (33 * (33 - i) + wj 33 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c34 : ∀ i ∈ Finset.Icc 1 34,
    1 ≤ wj 34 i ∧ wj 34 i ≤ 34 ∧ (34 * (34 - i) + wj 34 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c35 : ∀ i ∈ Finset.Icc 1 35,
    1 ≤ wj 35 i ∧ wj 35 i ≤ 35 ∧ (35 * (35 - i) + wj 35 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c36 : ∀ i ∈ Finset.Icc 1 36,
    1 ≤ wj 36 i ∧ wj 36 i ≤ 36 ∧ (36 * (36 - i) + wj 36 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c37 : ∀ i ∈ Finset.Icc 1 37,
    1 ≤ wj 37 i ∧ wj 37 i ≤ 37 ∧ (37 * (37 - i) + wj 37 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c38 : ∀ i ∈ Finset.Icc 1 38,
    1 ≤ wj 38 i ∧ wj 38 i ≤ 38 ∧ (38 * (38 - i) + wj 38 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c39 : ∀ i ∈ Finset.Icc 1 39,
    1 ≤ wj 39 i ∧ wj 39 i ≤ 39 ∧ (39 * (39 - i) + wj 39 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c40 : ∀ i ∈ Finset.Icc 1 40,
    1 ≤ wj 40 i ∧ wj 40 i ≤ 40 ∧ (40 * (40 - i) + wj 40 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c41 : ∀ i ∈ Finset.Icc 1 41,
    1 ≤ wj 41 i ∧ wj 41 i ≤ 41 ∧ (41 * (41 - i) + wj 41 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c42 : ∀ i ∈ Finset.Icc 1 42,
    1 ≤ wj 42 i ∧ wj 42 i ≤ 42 ∧ (42 * (42 - i) + wj 42 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c43 : ∀ i ∈ Finset.Icc 1 43,
    1 ≤ wj 43 i ∧ wj 43 i ≤ 43 ∧ (43 * (43 - i) + wj 43 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c44 : ∀ i ∈ Finset.Icc 1 44,
    1 ≤ wj 44 i ∧ wj 44 i ≤ 44 ∧ (44 * (44 - i) + wj 44 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c45 : ∀ i ∈ Finset.Icc 1 45,
    1 ≤ wj 45 i ∧ wj 45 i ≤ 45 ∧ (45 * (45 - i) + wj 45 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c46 : ∀ i ∈ Finset.Icc 1 46,
    1 ≤ wj 46 i ∧ wj 46 i ≤ 46 ∧ (46 * (46 - i) + wj 46 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c47 : ∀ i ∈ Finset.Icc 1 47,
    1 ≤ wj 47 i ∧ wj 47 i ≤ 47 ∧ (47 * (47 - i) + wj 47 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c48 : ∀ i ∈ Finset.Icc 1 48,
    1 ≤ wj 48 i ∧ wj 48 i ≤ 48 ∧ (48 * (48 - i) + wj 48 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c49 : ∀ i ∈ Finset.Icc 1 49,
    1 ≤ wj 49 i ∧ wj 49 i ≤ 49 ∧ (49 * (49 - i) + wj 49 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c50 : ∀ i ∈ Finset.Icc 1 50,
    1 ≤ wj 50 i ∧ wj 50 i ≤ 50 ∧ (50 * (50 - i) + wj 50 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c51 : ∀ i ∈ Finset.Icc 1 51,
    1 ≤ wj 51 i ∧ wj 51 i ≤ 51 ∧ (51 * (51 - i) + wj 51 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c52 : ∀ i ∈ Finset.Icc 1 52,
    1 ≤ wj 52 i ∧ wj 52 i ≤ 52 ∧ (52 * (52 - i) + wj 52 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c53 : ∀ i ∈ Finset.Icc 1 53,
    1 ≤ wj 53 i ∧ wj 53 i ≤ 53 ∧ (53 * (53 - i) + wj 53 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c54 : ∀ i ∈ Finset.Icc 1 54,
    1 ≤ wj 54 i ∧ wj 54 i ≤ 54 ∧ (54 * (54 - i) + wj 54 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c55 : ∀ i ∈ Finset.Icc 1 55,
    1 ≤ wj 55 i ∧ wj 55 i ≤ 55 ∧ (55 * (55 - i) + wj 55 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c56 : ∀ i ∈ Finset.Icc 1 56,
    1 ≤ wj 56 i ∧ wj 56 i ≤ 56 ∧ (56 * (56 - i) + wj 56 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c57 : ∀ i ∈ Finset.Icc 1 57,
    1 ≤ wj 57 i ∧ wj 57 i ≤ 57 ∧ (57 * (57 - i) + wj 57 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c58 : ∀ i ∈ Finset.Icc 1 58,
    1 ≤ wj 58 i ∧ wj 58 i ≤ 58 ∧ (58 * (58 - i) + wj 58 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c59 : ∀ i ∈ Finset.Icc 1 59,
    1 ≤ wj 59 i ∧ wj 59 i ≤ 59 ∧ (59 * (59 - i) + wj 59 i).Prime := by
  decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem c60 : ∀ i ∈ Finset.Icc 1 60,
    1 ≤ wj 60 i ∧ wj 60 i ≤ 60 ∧ (60 * (60 - i) + wj 60 i).Prime := by
  decide

end OMA.SierpinskiFin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_arxiv_2512_22413_R1.H1 := by
  intro n h2 h60 i hi1 hin
  have hi : i ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hi1, hin⟩
  interval_cases n
  · have hc := OMA.SierpinskiFin.c2 i hi
    exact ⟨OMA.SierpinskiFin.wj 2 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c3 i hi
    exact ⟨OMA.SierpinskiFin.wj 3 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c4 i hi
    exact ⟨OMA.SierpinskiFin.wj 4 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c5 i hi
    exact ⟨OMA.SierpinskiFin.wj 5 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c6 i hi
    exact ⟨OMA.SierpinskiFin.wj 6 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c7 i hi
    exact ⟨OMA.SierpinskiFin.wj 7 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c8 i hi
    exact ⟨OMA.SierpinskiFin.wj 8 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c9 i hi
    exact ⟨OMA.SierpinskiFin.wj 9 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c10 i hi
    exact ⟨OMA.SierpinskiFin.wj 10 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c11 i hi
    exact ⟨OMA.SierpinskiFin.wj 11 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c12 i hi
    exact ⟨OMA.SierpinskiFin.wj 12 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c13 i hi
    exact ⟨OMA.SierpinskiFin.wj 13 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c14 i hi
    exact ⟨OMA.SierpinskiFin.wj 14 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c15 i hi
    exact ⟨OMA.SierpinskiFin.wj 15 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c16 i hi
    exact ⟨OMA.SierpinskiFin.wj 16 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c17 i hi
    exact ⟨OMA.SierpinskiFin.wj 17 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c18 i hi
    exact ⟨OMA.SierpinskiFin.wj 18 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c19 i hi
    exact ⟨OMA.SierpinskiFin.wj 19 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c20 i hi
    exact ⟨OMA.SierpinskiFin.wj 20 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c21 i hi
    exact ⟨OMA.SierpinskiFin.wj 21 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c22 i hi
    exact ⟨OMA.SierpinskiFin.wj 22 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c23 i hi
    exact ⟨OMA.SierpinskiFin.wj 23 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c24 i hi
    exact ⟨OMA.SierpinskiFin.wj 24 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c25 i hi
    exact ⟨OMA.SierpinskiFin.wj 25 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c26 i hi
    exact ⟨OMA.SierpinskiFin.wj 26 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c27 i hi
    exact ⟨OMA.SierpinskiFin.wj 27 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c28 i hi
    exact ⟨OMA.SierpinskiFin.wj 28 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c29 i hi
    exact ⟨OMA.SierpinskiFin.wj 29 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c30 i hi
    exact ⟨OMA.SierpinskiFin.wj 30 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c31 i hi
    exact ⟨OMA.SierpinskiFin.wj 31 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c32 i hi
    exact ⟨OMA.SierpinskiFin.wj 32 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c33 i hi
    exact ⟨OMA.SierpinskiFin.wj 33 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c34 i hi
    exact ⟨OMA.SierpinskiFin.wj 34 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c35 i hi
    exact ⟨OMA.SierpinskiFin.wj 35 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c36 i hi
    exact ⟨OMA.SierpinskiFin.wj 36 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c37 i hi
    exact ⟨OMA.SierpinskiFin.wj 37 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c38 i hi
    exact ⟨OMA.SierpinskiFin.wj 38 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c39 i hi
    exact ⟨OMA.SierpinskiFin.wj 39 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c40 i hi
    exact ⟨OMA.SierpinskiFin.wj 40 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c41 i hi
    exact ⟨OMA.SierpinskiFin.wj 41 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c42 i hi
    exact ⟨OMA.SierpinskiFin.wj 42 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c43 i hi
    exact ⟨OMA.SierpinskiFin.wj 43 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c44 i hi
    exact ⟨OMA.SierpinskiFin.wj 44 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c45 i hi
    exact ⟨OMA.SierpinskiFin.wj 45 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c46 i hi
    exact ⟨OMA.SierpinskiFin.wj 46 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c47 i hi
    exact ⟨OMA.SierpinskiFin.wj 47 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c48 i hi
    exact ⟨OMA.SierpinskiFin.wj 48 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c49 i hi
    exact ⟨OMA.SierpinskiFin.wj 49 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c50 i hi
    exact ⟨OMA.SierpinskiFin.wj 50 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c51 i hi
    exact ⟨OMA.SierpinskiFin.wj 51 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c52 i hi
    exact ⟨OMA.SierpinskiFin.wj 52 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c53 i hi
    exact ⟨OMA.SierpinskiFin.wj 53 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c54 i hi
    exact ⟨OMA.SierpinskiFin.wj 54 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c55 i hi
    exact ⟨OMA.SierpinskiFin.wj 55 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c56 i hi
    exact ⟨OMA.SierpinskiFin.wj 56 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c57 i hi
    exact ⟨OMA.SierpinskiFin.wj 57 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c58 i hi
    exact ⟨OMA.SierpinskiFin.wj 58 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c59 i hi
    exact ⟨OMA.SierpinskiFin.wj 59 i, hc.1, hc.2.1, hc.2.2⟩
  · have hc := OMA.SierpinskiFin.c60 i hi
    exact ⟨OMA.SierpinskiFin.wj 60 i, hc.1, hc.2.1, hc.2.2⟩
