import OMAStatements.S_mo_228478
import Mathlib

open OMA.S_mo_228478

private lemma bound : 1 / 2 * Real.sqrt 2 * max 1 (Real.sqrt 5 / 2) < Real.sqrt 31213 / 200 := by
  have h : (2 : ℝ) ≤ Real.sqrt 5 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  rw [max_eq_right (by linarith : 1 ≤ Real.sqrt 5 / 2)]
  have e : Real.sqrt 2 * Real.sqrt 5 = Real.sqrt 10 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have a : Real.sqrt 10 < 16 / 5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have b : (170 : ℝ) ≤ Real.sqrt 31213 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_228478.main := by
  let b₁ : ℝ × ℝ := (1, 0)
  let b₂ : ℝ × ℝ := (1 / 2, 1)
  let c : ℝ := 49 / 100
  have hf : (⌊c⌋ : ℝ) = 0 := by norm_num [c]
  have hr : (round c : ℝ) = 0 := by norm_num [c]
  refine ⟨b₁, b₂, c • b₁ + c • b₂, c, c, ?_, rfl, ?_, ?_⟩
  · dsimp [LLLReduced, dot]; norm_num
  all_goals
    first | rw [hf] | rw [hr]
    dsimp [nrm, dot, b₁, b₂, c]
    norm_num
    exact bound
