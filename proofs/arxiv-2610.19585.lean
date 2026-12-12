import OMAStatements.S_arxiv_2610_19585
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_19585.main := by
  intro a b c t
  have hR : (4 * a ^ 2 - 1 : ℝ) = 1.318536110276 := by
    simp only [a]; norm_num
  have hs1 : (1.1482752763 : ℝ) < Real.sqrt (4 * a ^ 2 - 1) := by
    rw [hR]; apply Real.lt_sqrt_of_sq_lt; norm_num
  have hs2 : Real.sqrt (4 * a ^ 2 - 1) < 1.1482752764 := by
    rw [hR, Real.sqrt_lt' (by norm_num)]; norm_num
  have hq1 : (1.4142135623 : ℝ) < Real.sqrt 2 := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  have hq2 : Real.sqrt 2 < 1.4142135624 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  set s := Real.sqrt (4 * a ^ 2 - 1) with hs
  set q := Real.sqrt 2 with hq
  have spos : 0 < s := by linarith
  have qpos : 0 < q := by linarith
  have hab : a - b = 0.696599 := by
    simp only [a, b]; norm_num
  have ht : t = 0.696599 / s := by
    show (a - b) / s = _
    rw [hab]
  have ht1 : 0.696599 / 1.1482752764 < t := by
    rw [ht]; apply div_lt_div_of_pos_left (by norm_num) spos hs2
  have ht2 : t < 0.696599 / 1.1482752763 := by
    rw [ht]; apply div_lt_div_of_pos_left (by norm_num) (by norm_num) hs1
  have hc : c = 0.794982 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]; norm_num at ht1 ⊢; linarith
  · rw [lt_div_iff₀ qpos, hc]; norm_num at ht1 ⊢; nlinarith
  · rw [div_lt_iff₀ qpos, hc]; norm_num at ht2 ⊢; nlinarith
