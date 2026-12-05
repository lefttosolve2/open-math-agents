import OMAReductions.R_oeis_a068704_R1

-- Step oeis-a068704.R1.H1: hypothesis H1 of reduction oeis-a068704.R1
-- Credit: @58trgrgy2s-oss
-- For 1 ≤ n ≤ 10, explicit k (1 or 2) with powerConcat n k prime: 11, 421, 31, 41, 2551, 61, 71, 6481, 8191, 101, checked by norm_num.

theorem OMA.solution : OMA.R_oeis_a068704_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨1, le_refl _, by norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]⟩
  · exact ⟨1, le_refl _, by norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]⟩
  · exact ⟨1, le_refl _, by norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]⟩
  · exact ⟨1, le_refl _, by norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]⟩
  · exact ⟨1, le_refl _, by norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]⟩
  · exact ⟨2, by norm_num, by norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]⟩
  · exact ⟨1, le_refl _, by norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]⟩
