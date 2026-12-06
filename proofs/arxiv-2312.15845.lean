import OMAStatements.S_arxiv_2312_15845

private noncomputable def F (t : ℕ) : ℝ :=
  ((4 : ℝ) / 3 * (t : ℝ) ^ 2 + (104 : ℝ) / 9 * (t : ℝ) + (692 : ℝ) / 27) * (1 / 4 : ℝ) ^ t

private lemma F_sub_F_succ (t : ℕ) :
    F t - F (t + 1) = ((t : ℝ) + 4) ^ 2 * (1 / 4 : ℝ) ^ t := by
  unfold F
  push_cast
  rw [pow_succ]
  ring

private lemma F_nonneg (t : ℕ) : 0 ≤ F t := by
  unfold F
  positivity

private lemma sum_Ico_eq (T : ℕ) (hT : 1 ≤ T) :
    (∑ t ∈ Finset.Ico 1 T, ((t : ℝ) + 4) ^ 2 * (1 / 4 : ℝ) ^ t) = F 1 - F T := by
  induction T, hT using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih, ← F_sub_F_succ k]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_15845.main := by
  intro T
  by_cases hT : 1 ≤ T
  · rw [sum_Ico_eq T hT]
    have hF1 : F 1 = 260 / 27 := by unfold F; norm_num
    have hFT := F_nonneg T
    linarith
  · have hT0 : T = 0 := by omega
    subst hT0
    norm_num
