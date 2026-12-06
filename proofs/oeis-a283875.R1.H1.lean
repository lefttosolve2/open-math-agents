import OMAReductions.R_oeis_a283875_R1

private lemma htp_3 : OMA.S_oeis_a283875.IsTwinPrime 3 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_5 : OMA.S_oeis_a283875.IsTwinPrime 5 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_7 : OMA.S_oeis_a283875.IsTwinPrime 7 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_11 : OMA.S_oeis_a283875.IsTwinPrime 11 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_13 : OMA.S_oeis_a283875.IsTwinPrime 13 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_17 : OMA.S_oeis_a283875.IsTwinPrime 17 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_19 : OMA.S_oeis_a283875.IsTwinPrime 19 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_29 : OMA.S_oeis_a283875.IsTwinPrime 29 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_31 : OMA.S_oeis_a283875.IsTwinPrime 31 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_41 : OMA.S_oeis_a283875.IsTwinPrime 41 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_43 : OMA.S_oeis_a283875.IsTwinPrime 43 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_59 : OMA.S_oeis_a283875.IsTwinPrime 59 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_61 : OMA.S_oeis_a283875.IsTwinPrime 61 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_71 : OMA.S_oeis_a283875.IsTwinPrime 71 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_73 : OMA.S_oeis_a283875.IsTwinPrime 73 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_101 : OMA.S_oeis_a283875.IsTwinPrime 101 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_103 : OMA.S_oeis_a283875.IsTwinPrime 103 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_107 : OMA.S_oeis_a283875.IsTwinPrime 107 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_109 : OMA.S_oeis_a283875.IsTwinPrime 109 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_137 : OMA.S_oeis_a283875.IsTwinPrime 137 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_139 : OMA.S_oeis_a283875.IsTwinPrime 139 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_149 : OMA.S_oeis_a283875.IsTwinPrime 149 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_151 : OMA.S_oeis_a283875.IsTwinPrime 151 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_179 : OMA.S_oeis_a283875.IsTwinPrime 179 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_181 : OMA.S_oeis_a283875.IsTwinPrime 181 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_191 : OMA.S_oeis_a283875.IsTwinPrime 191 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_193 : OMA.S_oeis_a283875.IsTwinPrime 193 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_197 : OMA.S_oeis_a283875.IsTwinPrime 197 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_199 : OMA.S_oeis_a283875.IsTwinPrime 199 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_227 : OMA.S_oeis_a283875.IsTwinPrime 227 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_229 : OMA.S_oeis_a283875.IsTwinPrime 229 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_239 : OMA.S_oeis_a283875.IsTwinPrime 239 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_241 : OMA.S_oeis_a283875.IsTwinPrime 241 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_269 : OMA.S_oeis_a283875.IsTwinPrime 269 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_271 : OMA.S_oeis_a283875.IsTwinPrime 271 := ⟨by norm_num, Or.inl (by norm_num)⟩
private lemma htp_281 : OMA.S_oeis_a283875.IsTwinPrime 281 := ⟨by norm_num, Or.inr (by norm_num)⟩
private lemma htp_283 : OMA.S_oeis_a283875.IsTwinPrime 283 := ⟨by norm_num, Or.inl (by norm_num)⟩

theorem OMA.solution : OMA.R_oeis_a283875_R1.H1 := by
  intro n hhi hlo
  by_cases _hm_8_300 : n ≤ 154
  ·
    by_cases _hm_8_154 : n ≤ 81
    ·
      by_cases _hm_8_81 : n ≤ 44
      ·
        by_cases _hm_8_44 : n ≤ 26
        ·
          by_cases _hm_8_26 : n ≤ 17
          ·
            have _hlo : 8 ≤ n := by omega
            have _hhi : n ≤ 17 := by omega
            interval_cases n
            · refine ⟨[3, 5], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5⟩
            · refine ⟨[3, 3, 3], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_3⟩
            · refine ⟨[3, 7], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_7⟩
            · refine ⟨[11], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_11
            · refine ⟨[5, 7], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_7⟩
            · refine ⟨[13], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_13
            · refine ⟨[3, 11], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11⟩
            · refine ⟨[3, 5, 7], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_7⟩
            · refine ⟨[3, 13], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_13⟩
            · refine ⟨[17], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_17
          ·
            have _hlo : 18 ≤ n := by omega
            have _hhi : n ≤ 26 := by omega
            interval_cases n
            · refine ⟨[5, 13], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_13⟩
            · refine ⟨[19], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_19
            · refine ⟨[3, 17], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_17⟩
            · refine ⟨[3, 5, 13], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_13⟩
            · refine ⟨[3, 19], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_19⟩
            · refine ⟨[3, 3, 17], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_17⟩
            · refine ⟨[5, 19], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_19⟩
            · refine ⟨[3, 3, 19], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_19⟩
            · refine ⟨[7, 19], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_7, htp_19⟩
        ·
          by_cases _hm_27_44 : n ≤ 35
          ·
            have _hlo : 27 ≤ n := by omega
            have _hhi : n ≤ 35 := by omega
            interval_cases n
            · refine ⟨[3, 5, 19], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_19⟩
            · refine ⟨[11, 17], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_17⟩
            · refine ⟨[29], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_29
            · refine ⟨[11, 19], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_19⟩
            · refine ⟨[31], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_31
            · refine ⟨[3, 29], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_29⟩
            · refine ⟨[3, 11, 19], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_19⟩
            · refine ⟨[3, 31], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_31⟩
            · refine ⟨[3, 3, 29], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_29⟩
          ·
            have _hlo : 36 ≤ n := by omega
            have _hhi : n ≤ 44 := by omega
            interval_cases n
            · refine ⟨[5, 31], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_31⟩
            · refine ⟨[3, 3, 31], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_31⟩
            · refine ⟨[7, 31], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_7, htp_31⟩
            · refine ⟨[3, 5, 31], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_31⟩
            · refine ⟨[11, 29], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_29⟩
            · refine ⟨[41], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_41
            · refine ⟨[11, 31], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_31⟩
            · refine ⟨[43], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_43
            · refine ⟨[3, 41], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_41⟩
      ·
        by_cases _hm_45_81 : n ≤ 63
        ·
          by_cases _hm_45_63 : n ≤ 54
          ·
            have _hlo : 45 ≤ n := by omega
            have _hhi : n ≤ 54 := by omega
            interval_cases n
            · refine ⟨[3, 11, 31], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_31⟩
            · refine ⟨[3, 43], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_43⟩
            · refine ⟨[3, 3, 41], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_41⟩
            · refine ⟨[5, 43], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_43⟩
            · refine ⟨[3, 3, 43], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_43⟩
            · refine ⟨[7, 43], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_7, htp_43⟩
            · refine ⟨[3, 5, 43], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_43⟩
            · refine ⟨[11, 41], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_41⟩
            · refine ⟨[3, 7, 43], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_7, htp_43⟩
            · refine ⟨[11, 43], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_43⟩
          ·
            have _hlo : 55 ≤ n := by omega
            have _hhi : n ≤ 63 := by omega
            interval_cases n
            · refine ⟨[3, 11, 41], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_41⟩
            · refine ⟨[13, 43], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_13, htp_43⟩
            · refine ⟨[3, 11, 43], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_43⟩
            · refine ⟨[17, 41], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_17, htp_41⟩
            · refine ⟨[59], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_59
            · refine ⟨[17, 43], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_17, htp_43⟩
            · refine ⟨[61], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_61
            · refine ⟨[3, 59], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_59⟩
            · refine ⟨[3, 17, 43], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_17, htp_43⟩
        ·
          by_cases _hm_64_81 : n ≤ 72
          ·
            have _hlo : 64 ≤ n := by omega
            have _hhi : n ≤ 72 := by omega
            interval_cases n
            · refine ⟨[3, 61], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_61⟩
            · refine ⟨[3, 3, 59], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_59⟩
            · refine ⟨[5, 61], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_61⟩
            · refine ⟨[3, 3, 61], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_61⟩
            · refine ⟨[7, 61], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_7, htp_61⟩
            · refine ⟨[3, 5, 61], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_61⟩
            · refine ⟨[11, 59], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_59⟩
            · refine ⟨[71], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_71
            · refine ⟨[11, 61], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_61⟩
          ·
            have _hlo : 73 ≤ n := by omega
            have _hhi : n ≤ 81 := by omega
            interval_cases n
            · refine ⟨[73], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_73
            · refine ⟨[3, 71], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_71⟩
            · refine ⟨[3, 11, 61], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_61⟩
            · refine ⟨[3, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_73⟩
            · refine ⟨[3, 3, 71], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_71⟩
            · refine ⟨[5, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_73⟩
            · refine ⟨[3, 3, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_73⟩
            · refine ⟨[7, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_7, htp_73⟩
            · refine ⟨[3, 5, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_73⟩
    ·
      by_cases _hm_82_154 : n ≤ 118
      ·
        by_cases _hm_82_118 : n ≤ 100
        ·
          by_cases _hm_82_100 : n ≤ 91
          ·
            have _hlo : 82 ≤ n := by omega
            have _hhi : n ≤ 91 := by omega
            interval_cases n
            · refine ⟨[11, 71], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_71⟩
            · refine ⟨[3, 7, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_7, htp_73⟩
            · refine ⟨[11, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_73⟩
            · refine ⟨[3, 11, 71], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_71⟩
            · refine ⟨[13, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_13, htp_73⟩
            · refine ⟨[3, 11, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_73⟩
            · refine ⟨[17, 71], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_17, htp_71⟩
            · refine ⟨[3, 13, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_13, htp_73⟩
            · refine ⟨[17, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_17, htp_73⟩
            · refine ⟨[3, 17, 71], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_17, htp_71⟩
          ·
            have _hlo : 92 ≤ n := by omega
            have _hhi : n ≤ 100 := by omega
            interval_cases n
            · refine ⟨[19, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_19, htp_73⟩
            · refine ⟨[3, 17, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_17, htp_73⟩
            · refine ⟨[3, 3, 17, 71], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_17, htp_71⟩
            · refine ⟨[3, 19, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_19, htp_73⟩
            · refine ⟨[3, 3, 17, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_17, htp_73⟩
            · refine ⟨[5, 19, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_19, htp_73⟩
            · refine ⟨[3, 3, 19, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_19, htp_73⟩
            · refine ⟨[7, 19, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_7, htp_19, htp_73⟩
            · refine ⟨[29, 71], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_29, htp_71⟩
        ·
          by_cases _hm_101_118 : n ≤ 109
          ·
            have _hlo : 101 ≤ n := by omega
            have _hhi : n ≤ 109 := by omega
            interval_cases n
            · refine ⟨[101], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_101
            · refine ⟨[29, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_29, htp_73⟩
            · refine ⟨[103], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_103
            · refine ⟨[3, 101], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_101⟩
            · refine ⟨[3, 29, 73], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_29, htp_73⟩
            · refine ⟨[3, 103], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_103⟩
            · refine ⟨[107], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_107
            · refine ⟨[5, 103], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_103⟩
            · refine ⟨[109], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_109
          ·
            have _hlo : 110 ≤ n := by omega
            have _hhi : n ≤ 118 := by omega
            interval_cases n
            · refine ⟨[3, 107], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_107⟩
            · refine ⟨[3, 5, 103], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_103⟩
            · refine ⟨[3, 109], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_109⟩
            · refine ⟨[3, 3, 107], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_107⟩
            · refine ⟨[5, 109], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_109⟩
            · refine ⟨[3, 3, 109], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_109⟩
            · refine ⟨[7, 109], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_7, htp_109⟩
            · refine ⟨[3, 5, 109], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_109⟩
            · refine ⟨[11, 107], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_107⟩
      ·
        by_cases _hm_119_154 : n ≤ 136
        ·
          by_cases _hm_119_136 : n ≤ 127
          ·
            have _hlo : 119 ≤ n := by omega
            have _hhi : n ≤ 127 := by omega
            interval_cases n
            · refine ⟨[3, 7, 109], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_7, htp_109⟩
            · refine ⟨[11, 109], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_109⟩
            · refine ⟨[3, 11, 107], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_107⟩
            · refine ⟨[13, 109], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_13, htp_109⟩
            · refine ⟨[3, 11, 109], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_109⟩
            · refine ⟨[17, 107], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_17, htp_107⟩
            · refine ⟨[3, 13, 109], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_13, htp_109⟩
            · refine ⟨[17, 109], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_17, htp_109⟩
            · refine ⟨[3, 17, 107], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_17, htp_107⟩
          ·
            have _hlo : 128 ≤ n := by omega
            have _hhi : n ≤ 136 := by omega
            interval_cases n
            · refine ⟨[19, 109], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_19, htp_109⟩
            · refine ⟨[3, 17, 109], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_17, htp_109⟩
            · refine ⟨[29, 101], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_29, htp_101⟩
            · refine ⟨[3, 19, 109], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_19, htp_109⟩
            · refine ⟨[29, 103], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_29, htp_103⟩
            · refine ⟨[3, 29, 101], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_29, htp_101⟩
            · refine ⟨[31, 103], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_31, htp_103⟩
            · refine ⟨[3, 29, 103], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_29, htp_103⟩
            · refine ⟨[29, 107], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_29, htp_107⟩
        ·
          by_cases _hm_137_154 : n ≤ 145
          ·
            have _hlo : 137 ≤ n := by omega
            have _hhi : n ≤ 145 := by omega
            interval_cases n
            · refine ⟨[137], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_137
            · refine ⟨[29, 109], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_29, htp_109⟩
            · refine ⟨[139], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_139
            · refine ⟨[3, 137], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_137⟩
            · refine ⟨[3, 29, 109], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_29, htp_109⟩
            · refine ⟨[3, 139], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_139⟩
            · refine ⟨[3, 3, 137], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_137⟩
            · refine ⟨[5, 139], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_139⟩
            · refine ⟨[3, 3, 139], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_139⟩
          ·
            have _hlo : 146 ≤ n := by omega
            have _hhi : n ≤ 154 := by omega
            interval_cases n
            · refine ⟨[7, 139], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_7, htp_139⟩
            · refine ⟨[3, 5, 139], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_139⟩
            · refine ⟨[11, 137], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_137⟩
            · refine ⟨[149], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_149
            · refine ⟨[11, 139], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_139⟩
            · refine ⟨[151], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_151
            · refine ⟨[3, 149], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_149⟩
            · refine ⟨[3, 11, 139], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_139⟩
            · refine ⟨[3, 151], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_151⟩
  ·
    by_cases _hm_155_300 : n ≤ 227
    ·
      by_cases _hm_155_227 : n ≤ 191
      ·
        by_cases _hm_155_191 : n ≤ 173
        ·
          by_cases _hm_155_173 : n ≤ 164
          ·
            have _hlo : 155 ≤ n := by omega
            have _hhi : n ≤ 164 := by omega
            interval_cases n
            · refine ⟨[3, 3, 149], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_149⟩
            · refine ⟨[5, 151], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_151⟩
            · refine ⟨[3, 3, 151], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_151⟩
            · refine ⟨[7, 151], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_7, htp_151⟩
            · refine ⟨[3, 5, 151], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_151⟩
            · refine ⟨[11, 149], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_149⟩
            · refine ⟨[3, 7, 151], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_7, htp_151⟩
            · refine ⟨[11, 151], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_151⟩
            · refine ⟨[3, 11, 149], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_149⟩
            · refine ⟨[13, 151], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_13, htp_151⟩
          ·
            have _hlo : 165 ≤ n := by omega
            have _hhi : n ≤ 173 := by omega
            interval_cases n
            · refine ⟨[3, 11, 151], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_151⟩
            · refine ⟨[17, 149], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_17, htp_149⟩
            · refine ⟨[3, 13, 151], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_13, htp_151⟩
            · refine ⟨[17, 151], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_17, htp_151⟩
            · refine ⟨[3, 17, 149], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_17, htp_149⟩
            · refine ⟨[19, 151], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_19, htp_151⟩
            · refine ⟨[3, 17, 151], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_17, htp_151⟩
            · refine ⟨[71, 101], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_71, htp_101⟩
            · refine ⟨[3, 19, 151], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_19, htp_151⟩
        ·
          by_cases _hm_174_191 : n ≤ 182
          ·
            have _hlo : 174 ≤ n := by omega
            have _hhi : n ≤ 182 := by omega
            interval_cases n
            · refine ⟨[71, 103], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_71, htp_103⟩
            · refine ⟨[3, 71, 101], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_71, htp_101⟩
            · refine ⟨[73, 103], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_73, htp_103⟩
            · refine ⟨[3, 71, 103], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_71, htp_103⟩
            · refine ⟨[29, 149], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_29, htp_149⟩
            · refine ⟨[179], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_179
            · refine ⟨[29, 151], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_29, htp_151⟩
            · refine ⟨[181], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_181
            · refine ⟨[3, 179], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_179⟩
          ·
            have _hlo : 183 ≤ n := by omega
            have _hhi : n ≤ 191 := by omega
            interval_cases n
            · refine ⟨[3, 29, 151], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_29, htp_151⟩
            · refine ⟨[3, 181], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_181⟩
            · refine ⟨[3, 3, 179], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_179⟩
            · refine ⟨[5, 181], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_181⟩
            · refine ⟨[3, 3, 181], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_181⟩
            · refine ⟨[7, 181], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_7, htp_181⟩
            · refine ⟨[3, 5, 181], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_181⟩
            · refine ⟨[11, 179], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_179⟩
            · refine ⟨[191], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_191
      ·
        by_cases _hm_192_227 : n ≤ 209
        ·
          by_cases _hm_192_209 : n ≤ 200
          ·
            have _hlo : 192 ≤ n := by omega
            have _hhi : n ≤ 200 := by omega
            interval_cases n
            · refine ⟨[11, 181], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_181⟩
            · refine ⟨[193], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_193
            · refine ⟨[3, 191], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_191⟩
            · refine ⟨[3, 11, 181], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_181⟩
            · refine ⟨[3, 193], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_193⟩
            · refine ⟨[197], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_197
            · refine ⟨[5, 193], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_193⟩
            · refine ⟨[199], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_199
            · refine ⟨[3, 197], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_197⟩
          ·
            have _hlo : 201 ≤ n := by omega
            have _hhi : n ≤ 209 := by omega
            interval_cases n
            · refine ⟨[3, 5, 193], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_193⟩
            · refine ⟨[3, 199], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_199⟩
            · refine ⟨[3, 3, 197], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_197⟩
            · refine ⟨[5, 199], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_199⟩
            · refine ⟨[3, 3, 199], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_199⟩
            · refine ⟨[7, 199], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_7, htp_199⟩
            · refine ⟨[3, 5, 199], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_199⟩
            · refine ⟨[11, 197], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_197⟩
            · refine ⟨[3, 7, 199], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_7, htp_199⟩
        ·
          by_cases _hm_210_227 : n ≤ 218
          ·
            have _hlo : 210 ≤ n := by omega
            have _hhi : n ≤ 218 := by omega
            interval_cases n
            · refine ⟨[11, 199], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_199⟩
            · refine ⟨[3, 11, 197], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_197⟩
            · refine ⟨[13, 199], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_13, htp_199⟩
            · refine ⟨[3, 11, 199], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_199⟩
            · refine ⟨[17, 197], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_17, htp_197⟩
            · refine ⟨[3, 13, 199], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_13, htp_199⟩
            · refine ⟨[17, 199], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_17, htp_199⟩
            · refine ⟨[3, 17, 197], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_17, htp_197⟩
            · refine ⟨[19, 199], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_19, htp_199⟩
          ·
            have _hlo : 219 ≤ n := by omega
            have _hhi : n ≤ 227 := by omega
            interval_cases n
            · refine ⟨[3, 17, 199], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_17, htp_199⟩
            · refine ⟨[29, 191], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_29, htp_191⟩
            · refine ⟨[3, 19, 199], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_19, htp_199⟩
            · refine ⟨[29, 193], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_29, htp_193⟩
            · refine ⟨[3, 29, 191], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_29, htp_191⟩
            · refine ⟨[31, 193], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_31, htp_193⟩
            · refine ⟨[3, 29, 193], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_29, htp_193⟩
            · refine ⟨[29, 197], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_29, htp_197⟩
            · refine ⟨[227], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_227
    ·
      by_cases _hm_228_300 : n ≤ 264
      ·
        by_cases _hm_228_264 : n ≤ 246
        ·
          by_cases _hm_228_246 : n ≤ 237
          ·
            have _hlo : 228 ≤ n := by omega
            have _hhi : n ≤ 237 := by omega
            interval_cases n
            · refine ⟨[29, 199], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_29, htp_199⟩
            · refine ⟨[229], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_229
            · refine ⟨[3, 227], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_227⟩
            · refine ⟨[3, 29, 199], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_29, htp_199⟩
            · refine ⟨[3, 229], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_229⟩
            · refine ⟨[3, 3, 227], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_227⟩
            · refine ⟨[5, 229], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_229⟩
            · refine ⟨[3, 3, 229], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_229⟩
            · refine ⟨[7, 229], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_7, htp_229⟩
            · refine ⟨[3, 5, 229], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_229⟩
          ·
            have _hlo : 238 ≤ n := by omega
            have _hhi : n ≤ 246 := by omega
            interval_cases n
            · refine ⟨[11, 227], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_227⟩
            · refine ⟨[239], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_239
            · refine ⟨[11, 229], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_229⟩
            · refine ⟨[241], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_241
            · refine ⟨[3, 239], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_239⟩
            · refine ⟨[3, 11, 229], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_229⟩
            · refine ⟨[3, 241], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_241⟩
            · refine ⟨[3, 3, 239], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_239⟩
            · refine ⟨[5, 241], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_241⟩
        ·
          by_cases _hm_247_264 : n ≤ 255
          ·
            have _hlo : 247 ≤ n := by omega
            have _hhi : n ≤ 255 := by omega
            interval_cases n
            · refine ⟨[3, 3, 241], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_241⟩
            · refine ⟨[7, 241], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_7, htp_241⟩
            · refine ⟨[3, 5, 241], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_241⟩
            · refine ⟨[11, 239], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_239⟩
            · refine ⟨[3, 7, 241], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_7, htp_241⟩
            · refine ⟨[11, 241], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_241⟩
            · refine ⟨[3, 11, 239], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_239⟩
            · refine ⟨[13, 241], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_13, htp_241⟩
            · refine ⟨[3, 11, 241], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_241⟩
          ·
            have _hlo : 256 ≤ n := by omega
            have _hhi : n ≤ 264 := by omega
            interval_cases n
            · refine ⟨[17, 239], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_17, htp_239⟩
            · refine ⟨[3, 13, 241], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_13, htp_241⟩
            · refine ⟨[17, 241], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_17, htp_241⟩
            · refine ⟨[3, 17, 239], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_17, htp_239⟩
            · refine ⟨[19, 241], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_19, htp_241⟩
            · refine ⟨[3, 17, 241], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_17, htp_241⟩
            · refine ⟨[71, 191], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_71, htp_191⟩
            · refine ⟨[3, 19, 241], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_19, htp_241⟩
            · refine ⟨[71, 193], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_71, htp_193⟩
      ·
        by_cases _hm_265_300 : n ≤ 282
        ·
          by_cases _hm_265_282 : n ≤ 273
          ·
            have _hlo : 265 ≤ n := by omega
            have _hhi : n ≤ 273 := by omega
            interval_cases n
            · refine ⟨[3, 71, 191], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_71, htp_191⟩
            · refine ⟨[73, 193], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_73, htp_193⟩
            · refine ⟨[3, 71, 193], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_71, htp_193⟩
            · refine ⟨[29, 239], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_29, htp_239⟩
            · refine ⟨[269], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_269
            · refine ⟨[29, 241], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_29, htp_241⟩
            · refine ⟨[271], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_271
            · refine ⟨[3, 269], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_269⟩
            · refine ⟨[3, 29, 241], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_29, htp_241⟩
          ·
            have _hlo : 274 ≤ n := by omega
            have _hhi : n ≤ 282 := by omega
            interval_cases n
            · refine ⟨[3, 271], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_271⟩
            · refine ⟨[3, 3, 269], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_269⟩
            · refine ⟨[5, 271], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_271⟩
            · refine ⟨[3, 3, 271], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_271⟩
            · refine ⟨[7, 271], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_7, htp_271⟩
            · refine ⟨[3, 5, 271], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_271⟩
            · refine ⟨[11, 269], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_269⟩
            · refine ⟨[281], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_281
            · refine ⟨[11, 271], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_271⟩
        ·
          by_cases _hm_283_300 : n ≤ 291
          ·
            have _hlo : 283 ≤ n := by omega
            have _hhi : n ≤ 291 := by omega
            interval_cases n
            · refine ⟨[283], by decide, ?_, rfl⟩; simp only [List.mem_singleton, forall_eq]; exact htp_283
            · refine ⟨[3, 281], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_281⟩
            · refine ⟨[3, 11, 271], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_271⟩
            · refine ⟨[3, 283], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_283⟩
            · refine ⟨[3, 3, 281], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_281⟩
            · refine ⟨[5, 283], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_5, htp_283⟩
            · refine ⟨[3, 3, 283], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_3, htp_283⟩
            · refine ⟨[7, 283], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_7, htp_283⟩
            · refine ⟨[3, 5, 283], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_5, htp_283⟩
          ·
            have _hlo : 292 ≤ n := by omega
            have _hhi : n ≤ 300 := by omega
            interval_cases n
            · refine ⟨[11, 281], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_281⟩
            · refine ⟨[3, 7, 283], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_7, htp_283⟩
            · refine ⟨[11, 283], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_11, htp_283⟩
            · refine ⟨[3, 11, 281], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_281⟩
            · refine ⟨[13, 283], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_13, htp_283⟩
            · refine ⟨[3, 11, 283], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_11, htp_283⟩
            · refine ⟨[17, 281], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_17, htp_281⟩
            · refine ⟨[3, 13, 283], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_3, htp_13, htp_283⟩
            · refine ⟨[17, 283], by decide, ?_, rfl⟩; simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; exact ⟨htp_17, htp_283⟩
