import OMAStatements.S_oeis_a395149
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.NormNum

/-!
# OEIS A395149: the stated alternating row sum fails at n = 1; the corrected form

The entry (revision 20) states: the alternating row sum of index 2n is
A266091(n)^4 / 3^(2*n) / (2*n+1). The smallest failure is n = 1. Row 2 is
1, 5, 1: the characteristic polynomial x^2 + 5x + 1 of the 2 x 2 matrix with
rows (-1, -3) and (-1, -4). Its alternating sum is 1 - 5 + 1 = -3, while
A266091(1) = 3 and the stated value is 3^4 / (3^2 * 3) = 3.
Corrected form: the alternating row sum of index 2n is
(-1)^n * A266091(n)^4 / 3^(2*n) / (2*n+1). It agrees with the stated form for
even n, including the entry's example at n = 2, and differs in sign for every
odd n. It follows from the determinant evaluation of M. Ciucu, T. Eisenkoelbl,
C. Krattenthaler and D. Zare, Enumeration of lozenge tilings of hexagons with
a central triangular hole (arXiv:math/9912053, 1999), Theorem 11, equation
(3.3), at a = 2n and m = 2. The same signed formula is Theorem 35, equation
(3.25), at mu = 1, in C. Krattenthaler, Advanced Determinant Calculus (Sem.
Lothar. Combin. 42, 1999, the reference given in the entry; arXiv:math/9902004).
-/

open scoped BigOperators
open OMA.S_oeis_a395149

private theorem alternatingRowSum_one : alternatingRowSum 1 = -3 := by
  rw [alternatingRowSum, Matrix.eval_charpoly]
  change (Matrix.scalar (Fin 2) (-1 : ℚ) - negativePascal 2).det = -3
  rw [Matrix.det_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  norm_num [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply, negativePascal,
    h01, h10, Nat.choose_succ_succ]

private theorem conjecturedValue_one : conjecturedValue 1 = 3 := by
  norm_num [conjecturedValue, a266091, Finset.prod_range_succ, Nat.factorial_succ]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a395149.main) := by
  intro h
  have h₁ := h 1
  rw [alternatingRowSum_one, conjecturedValue_one] at h₁
  norm_num at h₁
