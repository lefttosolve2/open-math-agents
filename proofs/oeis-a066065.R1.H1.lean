import OMAReductions.R_oeis_a066065_R1

lemma oma_a066065_concat_three (p : ℕ) :
    OMA.S_oeis_a066065.concat p 3 = p * 10 + 3 := by
  unfold OMA.S_oeis_a066065.concat
  rw [Nat.digits_of_lt 10 3 (by norm_num) (by norm_num)]
  simp

lemma oma_a066065_concat_seven (p : ℕ) :
    OMA.S_oeis_a066065.concat p 7 = p * 10 + 7 := by
  unfold OMA.S_oeis_a066065.concat
  rw [Nat.digits_of_lt 10 7 (by norm_num) (by norm_num)]
  simp

theorem OMA.solution : OMA.R_oeis_a066065_R1.H1 := by
  intro p hp h5 h31
  interval_cases p
  all_goals first
    | (norm_num at hp; done)
    | (refine ⟨3, by norm_num, by norm_num, ?_⟩
       rw [oma_a066065_concat_three]
       norm_num
       done)
    | (refine ⟨7, by norm_num, by norm_num, ?_⟩
       rw [oma_a066065_concat_seven]
       norm_num
       done)
