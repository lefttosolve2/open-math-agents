import OMAStatements.S_arxiv_2205_11167
import Mathlib

namespace OMA.D220511

open OMA.S_arxiv_2205_11167

theorem key_main : type_of% @OMA.S_arxiv_2205_11167.main := by
  intro x hon
  set k : ℤ := ⌊x / 2⌋ with hk
  have h1 : (k : ℝ) ≤ x / 2 := Int.floor_le _
  have h2 : x / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  set x' := x - 2 * (k : ℝ) with hx'
  have hx0 : 0 ≤ x' := by rw [hx']; linarith
  have hx2 : x' < 2 := by rw [hx']; linarith
  by_cases hc : x' ≤ 3 / 2
  · have hmem : sphereB ∈ spinalSpheres := by simp [spinalSpheres]
    have h := hon k sphereB hmem
    simp only [SpinalSphere.Exterior, sphereB] at h
    rw [← hx'] at h
    have hu : (x' - 1) ^ 2 ≤ 1 := by nlinarith
    have hA : ((x' - 1) ^ 2 + 1) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (x' - 1)]
    have hB : (2 * x') ^ 2 ≤ 9 := by nlinarith
    nlinarith [h, hA, hB]
  · push_neg at hc
    have hmem : (⟨2, 0, 0, 4⟩ : SpinalSphere) ∈ spinalSpheres := by simp [spinalSpheres]
    have h := hon k ⟨2, 0, 0, 4⟩ hmem
    simp only [SpinalSphere.Exterior] at h
    rw [← hx'] at h
    have h3 : (x' - 2) ^ 2 < 1 / 4 := by nlinarith
    have h4 : 0 ≤ (x' - 2) ^ 2 := sq_nonneg _
    nlinarith

end OMA.D220511

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_11167.main := OMA.D220511.key_main
