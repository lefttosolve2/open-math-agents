import OMAStatements.S_arxiv_2307_06069
import Mathlib

/-!
By induction the `n`-th power of the unipotent matrix is `!![1, 2 n; 0, 1]`, and the product with
the second matrix is computed entry by entry.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_06069.main := by
  intro m
  have h : ∀ n : ℕ, (!![1, 2; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) ^ n =
      !![1, 2 * (n : ℂ); 0, 1] := by
    intro n
    induction n with
    | zero => rw [pow_zero, Matrix.one_fin_two, Nat.cast_zero, mul_zero]
    | succ n ih =>
      have e1 : (1 * 1 + 2 * (n : ℂ) * 0 : ℂ) = 1 := by ring
      have e2 : (1 * 2 + 2 * (n : ℂ) * 1 : ℂ) = 2 * ((n + 1 : ℕ) : ℂ) := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      have e3 : (0 * 1 + 1 * 0 : ℂ) = 0 := by ring
      have e4 : (0 * 2 + 1 * 1 : ℂ) = 1 := by ring
      rw [pow_succ, ih, Matrix.mul_fin_two, e1, e2, e3, e4]
  have f1 : (1 * 0 + 2 * (m : ℂ) * (-1 / 2) : ℂ) = -(m : ℂ) := by ring
  have f2 : (1 * 2 + 2 * (m : ℂ) * 0 : ℂ) = 2 := by ring
  have f3 : (0 * 0 + 1 * (-1 / 2) : ℂ) = -1 / 2 := by ring
  have f4 : (0 * 2 + 1 * 0 : ℂ) = 0 := by ring
  rw [h m, Matrix.mul_fin_two, f1, f2, f3, f4]
