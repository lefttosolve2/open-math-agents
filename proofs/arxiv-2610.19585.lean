import OMAStatements.S_arxiv_2610_19585
import Mathlib

/-!
Both square roots are enclosed in rational intervals by squaring
(1.1482752763 < √(4a²-1) < 1.1482752764 and 1.41421356 < √2 < 1.41421357);
the three inequalities then follow by clearing the positive denominators.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_19585.main := by
  have hs1 : (1.1482752763 : ℝ) < Real.sqrt (4 * (0.761337 : ℝ) ^ 2 - 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs2 : Real.sqrt (4 * (0.761337 : ℝ) ^ 2 - 1) < (1.1482752764 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hr1 : (1.41421356 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hr2 : Real.sqrt 2 < (1.41421357 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have key : ∀ S r : ℝ, (1.1482752763 : ℝ) < S → S < (1.1482752764 : ℝ) →
      (1.41421356 : ℝ) < r → r < (1.41421357 : ℝ) →
      (1.4016 : ℝ) < 0.794982 + (0.761337 - 0.064738) / S ∧
      (0.9911021 : ℝ) < (0.794982 + (0.761337 - 0.064738) / S) / r ∧
      (0.794982 + (0.761337 - 0.064738) / S) / r < (0.991103 : ℝ) := by
    intro S r h1 h2 h3 h4
    have hS : 0 < S := by linarith
    have hr : 0 < r := by linarith
    have ht1 : (0.60664808 : ℝ) < (0.761337 - 0.064738) / S := by
      rw [lt_div_iff₀ hS]
      linarith
    have ht2 : (0.761337 - 0.064738) / S < (0.60664809 : ℝ) := by
      rw [div_lt_iff₀ hS]
      linarith
    refine ⟨by linarith, ?_, ?_⟩
    · rw [lt_div_iff₀ hr]
      linarith
    · rw [div_lt_iff₀ hr]
      linarith
  exact key _ _ hs1 hs2 hr1 hr2
