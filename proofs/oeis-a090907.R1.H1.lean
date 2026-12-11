import OMAReductions.R_oeis_a090907_R1

theorem OMA.solution : OMA.R_oeis_a090907_R1.H1 := by
  intro n h25 h1000
  by_cases n<29;exact⟨29,by norm_num,by omega⟩
  by_cases n<31;exact⟨31,by norm_num,by omega⟩
  by_cases n<37;exact⟨37,by norm_num,by omega⟩
  by_cases n<43;exact⟨43,by norm_num,by omega⟩
  by_cases n<47;exact⟨47,by norm_num,by omega⟩
  by_cases n<53;exact⟨53,by norm_num,by omega⟩
  by_cases n<61;exact⟨61,by norm_num,by omega⟩
  by_cases n<73;exact⟨73,by norm_num,by omega⟩
  by_cases n<83;exact⟨83,by norm_num,by omega⟩
  by_cases n<97;exact⟨97,by norm_num,by omega⟩
  by_cases n<113;exact⟨113,by norm_num,by omega⟩
  by_cases n<131;exact⟨131,by norm_num,by omega⟩
  by_cases n<157;exact⟨157,by norm_num,by omega⟩
  by_cases n<181;exact⟨181,by norm_num,by omega⟩
  by_cases n<211;exact⟨211,by norm_num,by omega⟩
  by_cases n<251;exact⟨251,by norm_num,by omega⟩
  by_cases n<293;exact⟨293,by norm_num,by omega⟩
  by_cases n<349;exact⟨349,by norm_num,by omega⟩
  by_cases n<409;exact⟨409,by norm_num,by omega⟩
  by_cases n<487;exact⟨487,by norm_num,by omega⟩
  by_cases n<577;exact⟨577,by norm_num,by omega⟩
  by_cases n<691;exact⟨691,by norm_num,by omega⟩
  by_cases n<829;exact⟨829,by norm_num,by omega⟩
  by_cases n<991;exact⟨991,by norm_num,by omega⟩
  by_cases n<1187;exact⟨1187,by norm_num,by omega⟩
  omega
