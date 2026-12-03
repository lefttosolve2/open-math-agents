import OMAReductions.R_oeis_a079629_R1

-- Step oeis-a079629.R1.H1: hypothesis H1 of reduction oeis-a079629.R1
-- Credit: @richardhazinski-create

theorem OMA.solution : OMA.R_oeis_a079629_R1.H1 := by
  unfold OMA.R_oeis_a079629_R1.H1
  intro p hp300 hp hp2
  interval_cases p
  -- Close every branch where p or p + 2 is not prime: norm_num turns that
  -- hypothesis into False. In the 19 twin branches both hypotheses become True,
  -- the goal stays open, `done` fails, and `try` undoes the attempt.
  all_goals try (exfalso; revert hp; norm_num; done)
  all_goals try (exfalso; revert hp2; norm_num; done)
  -- The 19 open goals come in increasing order of p.
  · -- p = 3
    exact ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 5
    exact ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 11
    exact ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 17
    exact ⟨311, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 29
    exact ⟨857, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 41
    exact ⟨1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 59
    exact ⟨3527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 71
    exact ⟨5099, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 101
    exact ⟨10271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 107
    exact ⟨11489, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 137
    exact ⟨18911, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 149
    exact ⟨22271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 179
    exact ⟨32057, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 191
    exact ⟨36527, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 197
    exact ⟨38921, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 227
    exact ⟨51719, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 239
    exact ⟨57191, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 269
    exact ⟨72467, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · -- p = 281
    exact ⟨78977, by norm_num, by norm_num, by norm_num, by norm_num⟩
