import Mathlib

/-!
# Show matrix with a typical form has all eigenvalues being roots of unity

Source: https://mathoverflow.net/questions/511647
Credit: @zarnab222-dev

This states the cases n in {3, 5, 7} of the source's stronger conjecture A_n^n = I_N.
For odd n and N = binom(n+1, 2) the source defines an integer N x N matrix A_n: the upper
binom(n,2) rows are diag(C_1, ..., C_{n-1}) with C_1 = (1 1 1) and C_j the j x (j+1) matrix with ones
at (1,1), (1,2) and (a, a+1) for 2 <= a <= j; the lower n rows are L_n, with column blocks of lengths
3, 3, 4, ..., n, rows R_i (1 <= i <= n-1) equal to 0 left of the diagonal block, D_1 = (0,-1,-2),
D_i = (0,-1,...,-1,-2) on it, T_1j = (-1,-1,0,...,0) and T_ij = -e_(i+1) right of it, and a last row
with blocks p_1 = (0,0,1), p_j = (0,1,...,1). It conjectures chi_(A_n)(t) = (t^n - 1)^((n+1)/2) and,
as a stronger possible statement, A_n^n = I_N. The matrix is built row by row as lists below
(rows and columns indexed from 0), following that block description literally.
-/

namespace OMA.S_mo_511647

/-- The length of the j-th column block (j >= 1). -/
def blockLen (j : ℕ) : ℕ := if j = 1 then 3 else j + 1

/-- Row a (1-based) of C_j. -/
def cRow (j a : ℕ) : List ℤ :=
  if j = 1 then [1, 1, 1]
  else if a = 1 then 1 :: 1 :: List.replicate (j - 1) 0
  else (List.range (j + 1)).map (fun b => if b = a then 1 else 0)

/-- Concatenates the blocks f 1, ..., f (n-1) into one row. -/
def rowOf (n : ℕ) (f : ℕ → List ℤ) : List ℤ := ((List.range (n - 1)).map (fun k => f (k + 1))).flatten

/-- The upper rows diag(C_1, ..., C_{n-1}). -/
def upperRows (n : ℕ) : List (List ℤ) :=
  (List.range (n - 1)).flatMap (fun k =>
    (List.range (if k + 1 = 1 then 1 else k + 1)).map (fun a =>
      rowOf n (fun m => if m = k + 1 then cRow (k + 1) (a + 1) else List.replicate (blockLen m) 0)))

/-- The diagonal block D_i. -/
def dRow (i : ℕ) : List ℤ := if i = 1 then [0, -1, -2] else 0 :: List.replicate (i - 1) (-1) ++ [-2]

/-- The block T_im right of the diagonal (m > i). -/
def tRow (i m : ℕ) : List ℤ :=
  if i = 1 then -1 :: -1 :: List.replicate (blockLen m - 2) 0
  else (List.range (m + 1)).map (fun b => if b = i then -1 else 0)

/-- The row R_i of L_n. -/
def lowerRow (n i : ℕ) : List ℤ :=
  rowOf n (fun m => if m < i then List.replicate (blockLen m) 0 else if m = i then dRow i else tRow i m)

/-- The last row p of L_n. -/
def pRow (n : ℕ) : List ℤ := rowOf n (fun m => if m = 1 then [0, 0, 1] else 0 :: List.replicate m 1)

/-- All rows of A_n. -/
def rows (n : ℕ) : List (List ℤ) :=
  upperRows n ++ (List.range (n - 1)).map (fun k => lowerRow n (k + 1)) ++ [pRow n]

/-- The matrix A_n of size N = n(n+1)/2. -/
def A (n : ℕ) : Matrix (Fin (n * (n + 1) / 2)) (Fin (n * (n + 1) / 2)) ℤ :=
  Matrix.of fun r c => ((rows n).getD r.val []).getD c.val 0

theorem main : ∀ n ∈ ({3, 5, 7} : Finset ℕ), A n ^ n = 1 := by
  sorry

end OMA.S_mo_511647
