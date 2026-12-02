import OMAStatements.S_arxiv_2503_06459
import Mathlib

namespace OMA.S_arxiv_2503_06459

lemma solution_aux : ∀ z : ℝ, 0 < z →
    |Real.log (1 - Real.exp (-z))| ≤ max 1 (Real.log (2 / z)) := by
  intro z hz
  have hexp_lt : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpos : 0 < 1 - Real.exp (-z) := by linarith
  have hlog_neg : Real.log (1 - Real.exp (-z)) ≤ 0 :=
    Real.log_nonpos (le_of_lt hpos) (by linarith [Real.exp_pos (-z)])
  rw [abs_of_nonpos hlog_neg]
  rcases le_or_gt 1 z with hz1 | hz1
  · refine le_trans ?_ (le_max_left 1 _)
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h1 : Real.exp (-1 : ℝ) ≤ 1 - Real.exp (-z) := by
      have hle : Real.exp (-z) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have hinv : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      linarith
    have hlog := Real.log_le_log (Real.exp_pos (-1)) h1
    rw [Real.log_exp] at hlog
    linarith
  · refine le_trans ?_ (le_max_right 1 _)
    have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hz) 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    have hprod : 1 ≤ (1 - z / 2) * Real.exp z := by
      have h1 : 0 < 1 - z / 2 := by linarith
      have h2 : (1 - z / 2) * (1 + z + z ^ 2 / 2) ≤ (1 - z / 2) * Real.exp z :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt h1)
      have h3 : 1 ≤ (1 - z / 2) * (1 + z + z ^ 2 / 2) := by
        have hz3 : z ^ 3 < 2 * z := by nlinarith [sq_nonneg z]
        nlinarith
      linarith
    have hexp_le : Real.exp (-z) ≤ 1 - z / 2 := by
      rw [Real.exp_neg]
      have hpos_ez : 0 < Real.exp z := Real.exp_pos z
      rw [inv_le_iff_one_le_mul₀ hpos_ez]
      linarith
    have hsub : z / 2 ≤ 1 - Real.exp (-z) := by linarith
    have hlog := Real.log_le_log (by positivity) hsub
    have hinv_log : Real.log (2 / z) = -Real.log (z / 2) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv_log]
    linarith

end OMA.S_arxiv_2503_06459

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_06459.main := OMA.S_arxiv_2503_06459.solution_aux
