import OMAStatements.S_arxiv_2205_11167
import Mathlib

open OMA
open OMA.S_arxiv_2205_11167

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_11167.main := by
  intro x h
  let n : ℤ := Int.floor (x / 2)
  have hn1 : (n : ℝ) ≤ x / 2 := by
    dsimp [n]
    exact Int.floor_le (x / 2)
  have hn2 : x / 2 < (n : ℝ) + 1 := by
    dsimp [n]
    exact Int.lt_floor_add_one (x / 2)
  by_cases hc : x / 2 - (n : ℝ) < 1 / 2
  · have he := h (n - 1) ⟨2, 0, 0, 4⟩ (by simp [spinalSpheres])
    dsimp [SpinalSphere.Exterior] at he
    norm_num at he
    have hge : 4 ≤ (x - 2 * (n : ℝ)) ^ 4 := by
      convert he using 1 <;> norm_num <;> ring
    have hlow : 0 ≤ x - 2 * (n : ℝ) := by linarith
    have hhigh : x - 2 * (n : ℝ) < 1 := by linarith
    have hs : (x - 2 * (n : ℝ)) ^ 2 < 1 := by nlinarith
    have hsq : 0 ≤ (x - 2 * (n : ℝ)) ^ 2 := sq_nonneg _
    have hlt : (x - 2 * (n : ℝ)) ^ 4 < 1 := by nlinarith [hs]
    linarith
  · have hc' : 1 / 2 ≤ x / 2 - (n : ℝ) := le_of_not_gt hc
    have he := h n ⟨2, 0, 0, 4⟩ (by simp [spinalSpheres])
    dsimp [SpinalSphere.Exterior] at he
    norm_num at he
    have hge : 4 ≤ (x - 2 * ((n : ℝ) + 1)) ^ 4 := by
      convert he using 1 <;> norm_num <;> ring
    have hlow : -1 ≤ x - 2 * ((n : ℝ) + 1) := by linarith
    have hhigh : x - 2 * ((n : ℝ) + 1) ≤ 0 := by linarith
    have hs : (x - 2 * ((n : ℝ) + 1)) ^ 2 ≤ 1 := by nlinarith
    have hsq : 0 ≤ (x - 2 * ((n : ℝ) + 1)) ^ 2 := sq_nonneg _
    have hlt : (x - 2 * ((n : ℝ) + 1)) ^ 4 ≤ 1 := by nlinarith [hs]
    linarith
