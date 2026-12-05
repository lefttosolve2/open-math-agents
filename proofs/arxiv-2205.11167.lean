import OMAStatements.S_arxiv_2205_11167
import Mathlib

open OMA.S_arxiv_2205_11167 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2205_11167.main := by
  intro x h
  have h1 : (⌊x / 2⌋ : ℝ) ≤ x / 2 := Int.floor_le _
  have h2 : x / 2 < ⌊x / 2⌋ + 1 := Int.lt_floor_add_one _
  have hu0 : 0 ≤ x - 2 * (⌊x / 2⌋ : ℝ) := by linarith
  have hu2 : x - 2 * (⌊x / 2⌋ : ℝ) < 2 := by linarith
  by_cases hc : x - 2 * (⌊x / 2⌋ : ℝ) ≤ 1
  · have hk := h ⌊x / 2⌋ sphereB (by simp [spinalSpheres])
    have hk' : (16 : ℝ) ≤ ((x - 2 * (⌊x / 2⌋ : ℝ) - 1) ^ 2 + (0 - 1) ^ 2) ^ 2 +
        (0 + 4 * (⌊x / 2⌋ : ℝ) * 0 - 0 + 2 * (0 * 1 - (x - 2 * (⌊x / 2⌋ : ℝ)) * 1)) ^ 2 := hk
    generalize x - 2 * (⌊x / 2⌋ : ℝ) = u at hc hk' hu0
    have ha : (u - 1) ^ 2 ≤ 1 := by nlinarith
    have hb : ((u - 1) ^ 2 + 1) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (u - 1)]
    have hd : (2 * u) ^ 2 ≤ 4 := by nlinarith
    nlinarith
  · have hk := h ⌊x / 2⌋ ⟨2, 0, 0, 4⟩ (by simp [spinalSpheres])
    have hk' : (4 : ℝ) ≤ ((x - 2 * (⌊x / 2⌋ : ℝ) - 2) ^ 2 + (0 - 0) ^ 2) ^ 2 +
        (0 + 4 * (⌊x / 2⌋ : ℝ) * 0 - 0 + 2 * (0 * 2 - (x - 2 * (⌊x / 2⌋ : ℝ)) * 0)) ^ 2 := hk
    generalize x - 2 * (⌊x / 2⌋ : ℝ) = u at hc hk' hu2
    have ha : (u - 2) ^ 2 ≤ 1 := by nlinarith
    have hb : ((u - 2) ^ 2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (u - 2)]
    nlinarith
