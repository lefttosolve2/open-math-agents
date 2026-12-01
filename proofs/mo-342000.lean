import OMAStatements.S_mo_342000

-- Each branch supplies explicit witnesses and checks primality by trial division.
theorem OMA.solution : type_of% @OMA.S_mo_342000.main := by
  constructor
  · intro n hn hbound hodd
    obtain ⟨k, rfl⟩ := hodd
    have hlo : 1 ≤ k := by omega
    have hhi : k ≤ 49 := by omega
    interval_cases k
    · use 1, 2; norm_num
    · use 1, 4; norm_num
    · use 1, 6; norm_num
    · use 2, 7; norm_num
    · use 1, 10; norm_num
    · use 3, 10; norm_num
    · use 1, 14; norm_num
    · use 1, 16; norm_num
    · use 2, 17; norm_num
    · use 1, 20; norm_num
    · use 3, 20; norm_num
    · use 1, 24; norm_num
    · use 1, 26; norm_num
    · use 2, 27; norm_num
    · use 5, 26; norm_num
    · use 4, 29; norm_num
    · use 2, 33; norm_num
    · use 1, 36; norm_num
    · use 2, 37; norm_num
    · use 1, 40; norm_num
    · use 3, 40; norm_num
    · use 4, 41; norm_num
    · use 2, 45; norm_num
    · use 2, 47; norm_num
    · use 5, 46; norm_num
    · use 4, 49; norm_num
    · use 1, 54; norm_num
    · use 1, 56; norm_num
    · use 2, 57; norm_num
    · use 3, 58; norm_num
    · use 5, 58; norm_num
    · use 3, 62; norm_num
    · use 1, 66; norm_num
    · use 2, 67; norm_num
    · use 6, 65; norm_num
    · use 3, 70; norm_num
    · use 1, 74; norm_num
    · use 5, 72; norm_num
    · use 4, 75; norm_num
    · use 5, 76; norm_num
    · use 4, 79; norm_num
    · use 1, 84; norm_num
    · use 2, 85; norm_num
    · use 2, 87; norm_num
    · use 1, 90; norm_num
    · use 4, 89; norm_num
    · use 1, 94; norm_num
    · use 2, 95; norm_num
    · use 2, 97; norm_num
  · intro a ha hbound
    interval_cases a
    · use 1; norm_num
    · use 1; norm_num
    · use 2; norm_num
    · use 1; norm_num
    · use 2; norm_num
    · use 1; norm_num
    · use 2; norm_num
    · use 3; norm_num
    · use 4; norm_num
    · use 1; norm_num
    · use 4; norm_num
    · use 7; norm_num
    · use 2; norm_num
    · use 1; norm_num
    · use 2; norm_num
    · use 1; norm_num
    · use 2; norm_num
    · use 5; norm_num
    · use 6; norm_num
    · use 1; norm_num
    · use 4; norm_num
    · use 5; norm_num
    · use 8; norm_num
    · use 1; norm_num
    · use 4; norm_num
    · use 1; norm_num
    · use 2; norm_num
    · use 5; norm_num
    · use 4; norm_num
    · use 11; norm_num
    · use 4; norm_num
    · use 3; norm_num
    · use 2; norm_num
    · use 5; norm_num
    · use 2; norm_num
    · use 1; norm_num
    · use 2; norm_num
    · use 3; norm_num
    · use 10; norm_num
    · use 1; norm_num
    · use 4; norm_num
    · use 5; norm_num
    · use 8; norm_num
    · use 9; norm_num
    · use 2; norm_num
    · use 5; norm_num
    · use 2; norm_num
    · use 13; norm_num
    · use 4; norm_num
    · use 7; norm_num
