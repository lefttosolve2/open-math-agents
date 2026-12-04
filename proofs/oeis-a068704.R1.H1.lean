import OMAReductions.R_oeis_a068704_R1

theorem OMA.solution : OMA.R_oeis_a068704_R1.H1 := by
  unfold OMA.R_oeis_a068704_R1.H1
  intro n hn1 hn10
  interval_cases n
  · -- n = 1, k = 1 : 11
    refine ⟨1, le_refl 1, ?_⟩
    have h : OMA.S_oeis_a068704.powerConcat 1 1 = 11 := by
      norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]
    rw [h]
    norm_num
  · -- n = 2, k = 2 : 421
    refine ⟨2, by norm_num, ?_⟩
    have h : OMA.S_oeis_a068704.powerConcat 2 2 = 421 := by
      norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]
    rw [h]
    norm_num
  · -- n = 3, k = 1 : 31
    refine ⟨1, le_refl 1, ?_⟩
    have h : OMA.S_oeis_a068704.powerConcat 3 1 = 31 := by
      norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]
    rw [h]
    norm_num
  · -- n = 4, k = 1 : 41
    refine ⟨1, le_refl 1, ?_⟩
    have h : OMA.S_oeis_a068704.powerConcat 4 1 = 41 := by
      norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]
    rw [h]
    norm_num
  · -- n = 5, k = 2 : 2551
    refine ⟨2, by norm_num, ?_⟩
    have h : OMA.S_oeis_a068704.powerConcat 5 2 = 2551 := by
      norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]
    rw [h]
    norm_num
  · -- n = 6, k = 1 : 61
    refine ⟨1, le_refl 1, ?_⟩
    have h : OMA.S_oeis_a068704.powerConcat 6 1 = 61 := by
      norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]
    rw [h]
    norm_num
  · -- n = 7, k = 1 : 71
    refine ⟨1, le_refl 1, ?_⟩
    have h : OMA.S_oeis_a068704.powerConcat 7 1 = 71 := by
      norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]
    rw [h]
    norm_num
  · -- n = 8, k = 2 : 6481
    refine ⟨2, by norm_num, ?_⟩
    have h : OMA.S_oeis_a068704.powerConcat 8 2 = 6481 := by
      norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]
    rw [h]
    norm_num
  · -- n = 9, k = 2 : 8191
    refine ⟨2, by norm_num, ?_⟩
    have h : OMA.S_oeis_a068704.powerConcat 9 2 = 8191 := by
      norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]
    rw [h]
    norm_num
  · -- n = 10, k = 1 : 101
    refine ⟨1, le_refl 1, ?_⟩
    have h : OMA.S_oeis_a068704.powerConcat 10 1 = 101 := by
      norm_num [OMA.S_oeis_a068704.powerConcat, OMA.S_oeis_a068704.concat10]
    rw [h]
    norm_num

