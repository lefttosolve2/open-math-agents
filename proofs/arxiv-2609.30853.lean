import OMAStatements.S_arxiv_2609_30853
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30853.main := by
  intro e hnn h0 hrec n
  have h0' : e 0 ≤ 1 / 8 := by
    refine h0.trans ?_
    norm_num
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (0:ℝ) < (1/2)^n := by positivity
    have hp1 : (1/2:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hen : e n ≤ 1 / 8 := by nlinarith [hnn 0]
    have h := hrec n
    rw [pow_succ]
    nlinarith [hnn n, hnn 0, mul_nonneg (hnn n) (sub_nonneg.2 hen)]
