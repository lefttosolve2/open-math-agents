import OMAStatements.S_mo_43774

open OMA.S_mo_43774

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_43774.main := by
  have h1 : r 1 = 12 := by
    have hs : Nat.sqrt 1 = 1 := by norm_num
    have hs4 : Nat.sqrt (4 * 1) = 2 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h2 : r 2 = 6 := by
    have hs : Nat.sqrt 2 = 1 := by norm_num
    have hs4 : Nat.sqrt (4 * 2) = 2 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h3 : r 3 = 24 := by
    have hs : Nat.sqrt 3 = 1 := by norm_num
    have hs4 : Nat.sqrt (4 * 3) = 3 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h4 : r 4 = 12 := by
    have hs : Nat.sqrt 4 = 2 := by norm_num
    have hs4 : Nat.sqrt (4 * 4) = 4 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h5 : r 5 = 24 := by
    have hs : Nat.sqrt 5 = 2 := by norm_num
    have hs4 : Nat.sqrt (4 * 5) = 4 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h6 : r 6 = 8 := by
    have hs : Nat.sqrt 6 = 2 := by norm_num
    have hs4 : Nat.sqrt (4 * 6) = 4 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h7 : r 7 = 48 := by
    have hs : Nat.sqrt 7 = 2 := by norm_num
    have hs4 : Nat.sqrt (4 * 7) = 5 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h8 : r 8 = 6 := by
    have hs : Nat.sqrt 8 = 2 := by norm_num
    have hs4 : Nat.sqrt (4 * 8) = 5 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h9 : r 9 = 36 := by
    have hs : Nat.sqrt 9 = 3 := by norm_num
    have hs4 : Nat.sqrt (4 * 9) = 6 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h10 : r 10 = 24 := by
    have hs : Nat.sqrt 10 = 3 := by norm_num
    have hs4 : Nat.sqrt (4 * 10) = 6 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h11 : r 11 = 24 := by
    have hs : Nat.sqrt 11 = 3 := by norm_num
    have hs4 : Nat.sqrt (4 * 11) = 6 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h12 : r 12 = 24 := by
    have hs : Nat.sqrt 12 = 3 := by norm_num
    have hs4 : Nat.sqrt (4 * 12) = 6 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h13 : r 13 = 72 := by
    have hs : Nat.sqrt 13 = 3 := by norm_num
    have hs4 : Nat.sqrt (4 * 13) = 7 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h14 : r 14 = 0 := by
    have hs : Nat.sqrt 14 = 3 := by norm_num
    have hs4 : Nat.sqrt (4 * 14) = 7 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h15 : r 15 = 48 := by
    have hs : Nat.sqrt 15 = 3 := by norm_num
    have hs4 : Nat.sqrt (4 * 15) = 7 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h16 : r 16 = 12 := by
    have hs : Nat.sqrt 16 = 4 := by norm_num
    have hs4 : Nat.sqrt (4 * 16) = 8 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h17 : r 17 = 48 := by
    have hs : Nat.sqrt 17 = 4 := by norm_num
    have hs4 : Nat.sqrt (4 * 17) = 8 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h18 : r 18 = 30 := by
    have hs : Nat.sqrt 18 = 4 := by norm_num
    have hs4 : Nat.sqrt (4 * 18) = 8 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h19 : r 19 = 72 := by
    have hs : Nat.sqrt 19 = 4 := by norm_num
    have hs4 : Nat.sqrt (4 * 19) = 8 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have h20 : r 20 = 24 := by
    have hs : Nat.sqrt 20 = 4 := by norm_num
    have hs4 : Nat.sqrt (4 * 20) = 8 := by norm_num
    simp only [r, rInt, rHalf, hs, hs4]
    decide
  have key : (List.range 20).map (fun i => r (i + 1)) =
      [r 1, r 2, r 3, r 4, r 5, r 6, r 7, r 8, r 9, r 10,
       r 11, r 12, r 13, r 14, r 15, r 16, r 17, r 18, r 19, r 20] := rfl
  rw [key]
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
