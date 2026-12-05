import OMAStatements.S_mse_228941
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_228941.main := by
  intro x y z h1 h2 h3
  have hx : x < 0 := by nlinarith [sq_nonneg z]
  have hy : y < 0 := by nlinarith [sq_nonneg x]
  have hz : z < 0 := by nlinarith [sq_nonneg y]
  have e1 : (x - y) * (x + y) = 3 * (z - y) := by linear_combination h1 - h2
  have e2 : (y - z) * (y + z) = 3 * (x - z) := by linear_combination h2 - h3
  have e3 : (z - x) * (z + x) = 3 * (y - x) := by linear_combination h3 - h1
  have hxy : x = y := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have p1 : 0 < (x - y) * (x + y) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have hzy : y < z := by linarith
      have p2 : 0 < (y - z) * (y + z) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith
    · have p1 : (x - y) * (x + y) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      have hzy : z < y := by linarith
      have p2 : (y - z) * (y + z) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
  refine ⟨hxy, ?_⟩
  subst hxy
  have : (x - x) * (x + x) = 0 := by ring
  linarith
