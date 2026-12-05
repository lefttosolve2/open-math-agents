import OMAStatements.S_arxiv_2306_12308

open OMA.S_arxiv_2306_12308

namespace OMA.P_arxiv_2306_12308
end OMA.P_arxiv_2306_12308

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_12308.main := by
  intro M t hM ht hte
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  rcases eq_or_lt_of_le ht with h0 | hpos
  · subst h0
    simp
    nlinarith
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ t = s ^ 2 :=
    ⟨Real.sqrt t, Real.sqrt_pos.2 hpos, (Real.sq_sqrt ht).symm⟩
  have hL2 : Real.log s ≤ 4 * M ^ 2 := by
    have h := Real.log_le_log (by positivity) hte
    rw [Real.log_pow, Real.log_exp] at h
    push_cast at h
    linarith
  rw [Real.sqrt_sq hs0.le, Real.log_pow]
  push_cast
  have hL1 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs0
  have hL3 : Real.log s ≤ s / 8 + 1.08 := by
    have h8 := Real.log_le_sub_one_of_pos (show (0:ℝ) < s / 8 by positivity)
    rw [Real.log_div hs0.ne' (by norm_num)] at h8
    have h3 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      ring
    have h2 := Real.log_two_lt_d9
    linarith
  have hs2 : 0 < s ^ 2 := by positivity
  have hsq1 : 0 ≤ (s - 1) ^ 2 := sq_nonneg _
  have hMs : 0 ≤ (s - 1) ^ 2 * (M ^ 2 - 1) := mul_nonneg hsq1 (by linarith)
  rcases le_total s 4 with h4 | h4
  · have h1 : s ^ 2 * (2 * Real.log s) ≤ s ^ 2 * (2 * (s - 1)) := by gcongr
    nlinarith [mul_nonneg hsq1 (sub_nonneg.2 h4)]
  rcases le_total s 18 with h18 | h18
  · have h1 : s ^ 2 * (2 * Real.log s) ≤ s ^ 2 * (2 * (s / 8 + 1.08)) := by gcongr
    nlinarith [mul_nonneg (sq_nonneg (s - 4)) (sub_nonneg.2 h18), sq_nonneg (s - 4)]
  · have h1 : s ^ 2 * (2 * Real.log s) ≤ s ^ 2 * (2 * (4 * M ^ 2)) := by gcongr
    have h2 : 0 ≤ M ^ 2 * (s * (s - 18)) :=
      mul_nonneg (by positivity) (mul_nonneg hs0.le (by linarith))
    nlinarith
