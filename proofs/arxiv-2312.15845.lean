import OMAStatements.S_arxiv_2312_15845
import Mathlib

theorem OMA.closed_form (T : ℕ) (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Ico 1 T, ((t : ℝ) + 4)^2 * (1 / 4 : ℝ)^t)
      = 260 / 27 - (36 * ((T : ℝ) + 4)^2 + 24 * ((T : ℝ) + 4) + 20) / 27 * (1 / 4 : ℝ)^T := by
  induction T, hT using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, ih, pow_succ]
    push_cast
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15845.main := by
  intro T
  rcases Nat.eq_zero_or_pos T with h | h
  · subst h
    simp
  · rw [OMA.closed_form T h]
    have : 0 ≤ (36 * ((T : ℝ) + 4)^2 + 24 * ((T : ℝ) + 4) + 20) / 27 * (1 / 4 : ℝ)^T := by
      positivity
    linarith
