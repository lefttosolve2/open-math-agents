import OMAStatements.S_arxiv_2610_19585
import Mathlib

open OMA.S_arxiv_2610_19585

namespace OMA.P_arxiv_2610_19585
end OMA.P_arxiv_2610_19585

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_19585.main := by
  intro a b c t
  have hq : 4 * a ^ 2 - 1 = (1.318536110276 : ℝ) := by norm_num [a]
  have hab : a - b = (0.696599 : ℝ) := by norm_num [a, b]
  have ht : t = 0.696599 / Real.sqrt 1.318536110276 := by
    show (a - b) / Real.sqrt (4 * a ^ 2 - 1) = _
    rw [hq, hab]
  have hc : c = 0.794982 := rfl
  rw [ht, hc]
  have hs_lo : (1148275276 / 1000000000 : ℝ) < Real.sqrt 1.318536110276 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 1.318536110276 < (1148275277 / 1000000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hr_lo : (1414213562 / 1000000000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hr_hi : Real.sqrt 2 < (1414213563 / 1000000000 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  generalize Real.sqrt 1.318536110276 = s at *
  generalize Real.sqrt 2 = r at *
  have hs_pos : 0 < s := by linarith
  have hr_pos : 0 < r := by linarith
  have ht_lo : (606648086 / 1000000000 : ℝ) < 0.696599 / s := by
    rw [lt_div_iff₀ hs_pos]; norm_num; nlinarith
  have ht_hi : 0.696599 / s < (606648088 / 1000000000 : ℝ) := by
    rw [div_lt_iff₀ hs_pos]; norm_num; nlinarith
  refine ⟨?_, ?_, ?_⟩
  · norm_num; linarith
  · rw [lt_div_iff₀ hr_pos]; norm_num; nlinarith
  · rw [div_lt_iff₀ hr_pos]; norm_num; nlinarith
