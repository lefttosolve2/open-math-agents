import OMAStatements.S_arxiv_2106_11441
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11441.main := by
  intro L _ _ G _ bracket _ skew jacobi i j x y hx hy hi hj
  have h1 : Odd (i * j) := Int.odd_mul.2 ⟨hi, hj⟩
  have h2 : Odd (i * i) := Int.odd_mul.2 ⟨hi, hi⟩
  have h3 : Odd (j * i) := Int.odd_mul.2 ⟨hj, hi⟩
  have J := jacobi i i j x x y hx hx hy
  have S := skew j i y x hy hx
  rw [Odd.neg_one_zpow h3, neg_neg, one_smul] at S
  rw [Odd.neg_one_zpow h1, Odd.neg_one_zpow h2, Odd.neg_one_zpow h3, S] at J
  simp only [neg_one_smul] at J
  have e : (-2 : ℝ) • bracket (bracket x y) x = -(bracket (bracket x y) x) - bracket (bracket x y) x := by
    rw [show (-2 : ℝ) = -1 - 1 by norm_num, sub_smul, neg_one_smul, one_smul]
  rw [e]
  rw [← sub_eq_zero, ← neg_eq_zero, ← J]
  abel
