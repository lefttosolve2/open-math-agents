import OMAReductions.R_oeis_a185145_R1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a185145_R1.H1 := by
  intro n hn h1
  interval_cases n <;> first|(refine⟨6,?_⟩;norm_num;done)|(refine⟨12,?_⟩;norm_num;done)|(refine⟨30,?_⟩;norm_num;done)|(refine⟨18,?_⟩;norm_num;done)|(refine⟨4,?_⟩;norm_num;done)|(refine⟨42,?_⟩;norm_num;done)|(refine⟨60,?_⟩;norm_num;done)|(refine⟨180,?_⟩;norm_num;done)|(refine⟨150,?_⟩;norm_num;done)|(refine⟨600,?_⟩;norm_num;done)|(refine⟨420,?_⟩;norm_num;done)|(refine⟨270,?_⟩;norm_num;done)|(refine⟨102,?_⟩;norm_num;done)|(refine⟨192,?_⟩;norm_num;done)|(refine⟨462,?_⟩;norm_num;done)|(refine⟨108,?_⟩;norm_num;done)|(refine⟨570,?_⟩;norm_num;done)|(refine⟨72,?_⟩;norm_num;done)|(refine⟨1230,?_⟩;norm_num;done)|(refine⟨198,?_⟩;norm_num;done)|(refine⟨522,?_⟩;norm_num;done)|(refine⟨1050,?_⟩;norm_num;done)|(refine⟨432,?_⟩;norm_num;done)|(refine⟨822,?_⟩;norm_num;done)|(refine⟨1950,?_⟩;norm_num;done)|(refine⟨1620,?_⟩;norm_num;done)|(refine⟨2310,?_⟩;norm_num;done)|(refine⟨240,?_⟩;norm_num;done)|(refine⟨5100,?_⟩;norm_num;done)|(refine⟨2088,?_⟩;norm_num;done)
