import OMAReductions.R_oeis_a282172_R1

theorem OMA.solution : OMA.R_oeis_a282172_R1.H1 := by
  intro n hhi
  by_cases _hm_0_300 : n ≤ 150
  ·
    by_cases _hm_0_150 : n ≤ 75
    ·
      by_cases _hm_0_75 : n ≤ 37
      ·
        by_cases _hm_0_37 : n ≤ 18
        ·
          have _hlo : 0 ≤ n := by omega
          have _hhi : n ≤ 18 := by omega
          interval_cases n
          · exact ⟨0, 0, 0, 0, 0, rfl⟩
          · exact ⟨0, 0, 0, 0, 1, rfl⟩
          · exact ⟨0, 0, 0, 1, 1, rfl⟩
          · exact ⟨0, 0, 1, 1, 1, rfl⟩
          · exact ⟨0, 0, 0, 0, 2, rfl⟩
          · exact ⟨0, 0, 0, 1, 2, rfl⟩
          · exact ⟨0, 0, 1, 1, 2, rfl⟩
          · exact ⟨0, 1, 1, 1, 2, rfl⟩
          · exact ⟨0, 0, 0, 2, 2, rfl⟩
          · exact ⟨0, 0, 1, 2, 2, rfl⟩
          · exact ⟨0, 0, 0, 0, 3, rfl⟩
          · exact ⟨0, 0, 0, 1, 3, rfl⟩
          · exact ⟨0, 0, 1, 1, 3, rfl⟩
          · exact ⟨0, 1, 1, 1, 3, rfl⟩
          · exact ⟨0, 0, 0, 2, 3, rfl⟩
          · exact ⟨0, 0, 1, 2, 3, rfl⟩
          · exact ⟨0, 1, 1, 2, 3, rfl⟩
          · exact ⟨1, 1, 1, 2, 3, rfl⟩
          · exact ⟨0, 0, 2, 2, 3, rfl⟩
        ·
          have _hlo : 19 ≤ n := by omega
          have _hhi : n ≤ 37 := by omega
          interval_cases n
          · exact ⟨0, 1, 2, 2, 3, rfl⟩
          · exact ⟨0, 0, 0, 0, 4, rfl⟩
          · exact ⟨0, 0, 0, 1, 4, rfl⟩
          · exact ⟨0, 0, 1, 1, 4, rfl⟩
          · exact ⟨0, 1, 1, 1, 4, rfl⟩
          · exact ⟨0, 0, 0, 2, 4, rfl⟩
          · exact ⟨0, 0, 1, 2, 4, rfl⟩
          · exact ⟨0, 1, 1, 2, 4, rfl⟩
          · exact ⟨1, 1, 1, 2, 4, rfl⟩
          · exact ⟨0, 0, 2, 2, 4, rfl⟩
          · exact ⟨0, 1, 2, 2, 4, rfl⟩
          · exact ⟨0, 0, 0, 3, 4, rfl⟩
          · exact ⟨0, 0, 1, 3, 4, rfl⟩
          · exact ⟨0, 1, 1, 3, 4, rfl⟩
          · exact ⟨1, 1, 1, 3, 4, rfl⟩
          · exact ⟨0, 0, 2, 3, 4, rfl⟩
          · exact ⟨0, 0, 0, 0, 5, rfl⟩
          · exact ⟨0, 0, 0, 1, 5, rfl⟩
          · exact ⟨0, 0, 1, 1, 5, rfl⟩
      ·
        by_cases _hm_38_75 : n ≤ 56
        ·
          have _hlo : 38 ≤ n := by omega
          have _hhi : n ≤ 56 := by omega
          interval_cases n
          · exact ⟨0, 1, 1, 1, 5, rfl⟩
          · exact ⟨0, 0, 0, 2, 5, rfl⟩
          · exact ⟨0, 0, 0, 4, 4, rfl⟩
          · exact ⟨0, 0, 1, 4, 4, rfl⟩
          · exact ⟨0, 1, 1, 4, 4, rfl⟩
          · exact ⟨0, 0, 2, 2, 5, rfl⟩
          · exact ⟨0, 0, 2, 4, 4, rfl⟩
          · exact ⟨0, 0, 0, 3, 5, rfl⟩
          · exact ⟨0, 0, 1, 3, 5, rfl⟩
          · exact ⟨0, 1, 1, 3, 5, rfl⟩
          · exact ⟨0, 2, 2, 4, 4, rfl⟩
          · exact ⟨0, 0, 2, 3, 5, rfl⟩
          · exact ⟨0, 0, 3, 4, 4, rfl⟩
          · exact ⟨0, 1, 3, 4, 4, rfl⟩
          · exact ⟨1, 1, 3, 4, 4, rfl⟩
          · exact ⟨0, 2, 2, 3, 5, rfl⟩
          · exact ⟨0, 2, 3, 4, 4, rfl⟩
          · exact ⟨0, 0, 0, 4, 5, rfl⟩
          · exact ⟨0, 0, 0, 0, 6, rfl⟩
        ·
          have _hlo : 57 ≤ n := by omega
          have _hhi : n ≤ 75 := by omega
          interval_cases n
          · exact ⟨0, 0, 0, 1, 6, rfl⟩
          · exact ⟨0, 0, 1, 1, 6, rfl⟩
          · exact ⟨0, 0, 2, 4, 5, rfl⟩
          · exact ⟨0, 0, 0, 2, 6, rfl⟩
          · exact ⟨0, 0, 1, 2, 6, rfl⟩
          · exact ⟨0, 1, 1, 2, 6, rfl⟩
          · exact ⟨0, 2, 2, 4, 5, rfl⟩
          · exact ⟨0, 0, 2, 2, 6, rfl⟩
          · exact ⟨0, 0, 3, 4, 5, rfl⟩
          · exact ⟨0, 0, 0, 3, 6, rfl⟩
          · exact ⟨0, 0, 1, 3, 6, rfl⟩
          · exact ⟨0, 1, 1, 3, 6, rfl⟩
          · exact ⟨0, 2, 3, 4, 5, rfl⟩
          · exact ⟨0, 0, 0, 5, 5, rfl⟩
          · exact ⟨0, 0, 1, 5, 5, rfl⟩
          · exact ⟨0, 1, 1, 5, 5, rfl⟩
          · exact ⟨1, 1, 1, 5, 5, rfl⟩
          · exact ⟨0, 0, 2, 5, 5, rfl⟩
          · exact ⟨0, 0, 4, 4, 5, rfl⟩
    ·
      by_cases _hm_76_150 : n ≤ 113
      ·
        by_cases _hm_76_113 : n ≤ 94
        ·
          have _hlo : 76 ≤ n := by omega
          have _hhi : n ≤ 94 := by omega
          interval_cases n
          · exact ⟨0, 0, 0, 4, 6, rfl⟩
          · exact ⟨0, 0, 1, 4, 6, rfl⟩
          · exact ⟨0, 1, 1, 4, 6, rfl⟩
          · exact ⟨0, 2, 4, 4, 5, rfl⟩
          · exact ⟨0, 0, 2, 4, 6, rfl⟩
          · exact ⟨0, 1, 2, 4, 6, rfl⟩
          · exact ⟨1, 1, 2, 4, 6, rfl⟩
          · exact ⟨2, 2, 4, 4, 5, rfl⟩
          · exact ⟨0, 0, 0, 0, 7, rfl⟩
          · exact ⟨0, 0, 0, 1, 7, rfl⟩
          · exact ⟨0, 0, 1, 1, 7, rfl⟩
          · exact ⟨0, 1, 1, 1, 7, rfl⟩
          · exact ⟨0, 0, 0, 2, 7, rfl⟩
          · exact ⟨0, 0, 1, 2, 7, rfl⟩
          · exact ⟨0, 0, 4, 5, 5, rfl⟩
          · exact ⟨0, 0, 0, 5, 6, rfl⟩
          · exact ⟨0, 0, 1, 5, 6, rfl⟩
          · exact ⟨0, 1, 1, 5, 6, rfl⟩
          · exact ⟨0, 0, 0, 3, 7, rfl⟩
        ·
          have _hlo : 95 ≤ n := by omega
          have _hhi : n ≤ 113 := by omega
          interval_cases n
          · exact ⟨0, 0, 1, 3, 7, rfl⟩
          · exact ⟨0, 0, 4, 4, 6, rfl⟩
          · exact ⟨0, 1, 4, 4, 6, rfl⟩
          · exact ⟨0, 0, 2, 3, 7, rfl⟩
          · exact ⟨0, 1, 2, 3, 7, rfl⟩
          · exact ⟨0, 2, 4, 4, 6, rfl⟩
          · exact ⟨0, 0, 3, 5, 6, rfl⟩
          · exact ⟨0, 1, 3, 5, 6, rfl⟩
          · exact ⟨1, 1, 3, 5, 6, rfl⟩
          · exact ⟨0, 0, 0, 4, 7, rfl⟩
          · exact ⟨0, 0, 1, 4, 7, rfl⟩
          · exact ⟨0, 1, 1, 4, 7, rfl⟩
          · exact ⟨1, 1, 1, 4, 7, rfl⟩
          · exact ⟨0, 0, 2, 4, 7, rfl⟩
          · exact ⟨0, 1, 2, 4, 7, rfl⟩
          · exact ⟨0, 4, 4, 5, 5, rfl⟩
          · exact ⟨0, 0, 4, 5, 6, rfl⟩
          · exact ⟨0, 0, 0, 6, 6, rfl⟩
          · exact ⟨0, 0, 1, 6, 6, rfl⟩
      ·
        by_cases _hm_114_150 : n ≤ 132
        ·
          have _hlo : 114 ≤ n := by omega
          have _hhi : n ≤ 132 := by omega
          interval_cases n
          · exact ⟨0, 0, 3, 4, 7, rfl⟩
          · exact ⟨0, 1, 3, 4, 7, rfl⟩
          · exact ⟨0, 0, 2, 6, 6, rfl⟩
          · exact ⟨0, 1, 2, 6, 6, rfl⟩
          · exact ⟨0, 2, 3, 4, 7, rfl⟩
          · exact ⟨0, 0, 0, 5, 7, rfl⟩
          · exact ⟨0, 0, 0, 0, 8, rfl⟩
          · exact ⟨0, 0, 0, 1, 8, rfl⟩
          · exact ⟨0, 0, 1, 1, 8, rfl⟩
          · exact ⟨0, 0, 2, 5, 7, rfl⟩
          · exact ⟨0, 0, 0, 2, 8, rfl⟩
          · exact ⟨0, 0, 1, 2, 8, rfl⟩
          · exact ⟨0, 0, 5, 5, 6, rfl⟩
          · exact ⟨0, 1, 5, 5, 6, rfl⟩
          · exact ⟨0, 0, 2, 2, 8, rfl⟩
          · exact ⟨0, 0, 3, 5, 7, rfl⟩
          · exact ⟨0, 0, 0, 3, 8, rfl⟩
          · exact ⟨0, 0, 1, 3, 8, rfl⟩
          · exact ⟨0, 0, 4, 6, 6, rfl⟩
        ·
          have _hlo : 133 ≤ n := by omega
          have _hhi : n ≤ 150 := by omega
          interval_cases n
          · exact ⟨0, 1, 4, 6, 6, rfl⟩
          · exact ⟨0, 0, 2, 3, 8, rfl⟩
          · exact ⟨0, 1, 2, 3, 8, rfl⟩
          · exact ⟨0, 2, 4, 6, 6, rfl⟩
          · exact ⟨1, 2, 4, 6, 6, rfl⟩
          · exact ⟨0, 2, 2, 3, 8, rfl⟩
          · exact ⟨0, 0, 4, 5, 7, rfl⟩
          · exact ⟨0, 0, 0, 4, 8, rfl⟩
          · exact ⟨0, 0, 1, 4, 8, rfl⟩
          · exact ⟨0, 1, 1, 4, 8, rfl⟩
          · exact ⟨0, 2, 4, 5, 7, rfl⟩
          · exact ⟨0, 0, 2, 4, 8, rfl⟩
          · exact ⟨0, 1, 2, 4, 8, rfl⟩
          · exact ⟨0, 4, 5, 5, 6, rfl⟩
          · exact ⟨0, 0, 5, 6, 6, rfl⟩
          · exact ⟨0, 1, 5, 6, 6, rfl⟩
          · exact ⟨0, 3, 4, 5, 7, rfl⟩
          · exact ⟨0, 0, 3, 4, 8, rfl⟩
  ·
    by_cases _hm_151_300 : n ≤ 225
    ·
      by_cases _hm_151_225 : n ≤ 188
      ·
        by_cases _hm_151_188 : n ≤ 169
        ·
          have _hlo : 151 ≤ n := by omega
          have _hhi : n ≤ 169 := by omega
          interval_cases n
          · exact ⟨0, 1, 3, 4, 8, rfl⟩
          · exact ⟨0, 4, 4, 6, 6, rfl⟩
          · exact ⟨1, 4, 4, 6, 6, rfl⟩
          · exact ⟨0, 0, 5, 5, 7, rfl⟩
          · exact ⟨0, 0, 0, 5, 8, rfl⟩
          · exact ⟨0, 0, 1, 5, 8, rfl⟩
          · exact ⟨0, 1, 1, 5, 8, rfl⟩
          · exact ⟨0, 2, 5, 5, 7, rfl⟩
          · exact ⟨0, 0, 2, 5, 8, rfl⟩
          · exact ⟨0, 0, 4, 4, 8, rfl⟩
          · exact ⟨0, 1, 4, 4, 8, rfl⟩
          · exact ⟨1, 1, 4, 4, 8, rfl⟩
          · exact ⟨0, 2, 2, 5, 8, rfl⟩
          · exact ⟨0, 2, 4, 4, 8, rfl⟩
          · exact ⟨0, 0, 0, 0, 9, rfl⟩
          · exact ⟨0, 0, 0, 1, 9, rfl⟩
          · exact ⟨0, 0, 1, 1, 9, rfl⟩
          · exact ⟨0, 0, 0, 7, 7, rfl⟩
          · exact ⟨0, 0, 0, 2, 9, rfl⟩
        ·
          have _hlo : 170 ≤ n := by omega
          have _hhi : n ≤ 188 := by omega
          interval_cases n
          · exact ⟨0, 0, 1, 2, 9, rfl⟩
          · exact ⟨0, 1, 1, 2, 9, rfl⟩
          · exact ⟨0, 0, 2, 7, 7, rfl⟩
          · exact ⟨0, 0, 2, 2, 9, rfl⟩
          · exact ⟨0, 1, 2, 2, 9, rfl⟩
          · exact ⟨0, 0, 0, 3, 9, rfl⟩
          · exact ⟨0, 0, 0, 6, 8, rfl⟩
          · exact ⟨0, 0, 1, 6, 8, rfl⟩
          · exact ⟨0, 0, 3, 7, 7, rfl⟩
          · exact ⟨0, 0, 2, 3, 9, rfl⟩
          · exact ⟨0, 0, 2, 6, 8, rfl⟩
          · exact ⟨0, 1, 2, 6, 8, rfl⟩
          · exact ⟨0, 2, 3, 7, 7, rfl⟩
          · exact ⟨0, 2, 2, 3, 9, rfl⟩
          · exact ⟨0, 2, 2, 6, 8, rfl⟩
          · exact ⟨0, 0, 0, 4, 9, rfl⟩
          · exact ⟨0, 0, 1, 4, 9, rfl⟩
          · exact ⟨0, 1, 1, 4, 9, rfl⟩
          · exact ⟨0, 0, 4, 7, 7, rfl⟩
      ·
        by_cases _hm_189_225 : n ≤ 207
        ·
          have _hlo : 189 ≤ n := by omega
          have _hhi : n ≤ 207 := by omega
          interval_cases n
          · exact ⟨0, 0, 2, 4, 9, rfl⟩
          · exact ⟨0, 0, 5, 5, 8, rfl⟩
          · exact ⟨0, 1, 5, 5, 8, rfl⟩
          · exact ⟨0, 2, 4, 7, 7, rfl⟩
          · exact ⟨0, 2, 2, 4, 9, rfl⟩
          · exact ⟨0, 2, 5, 5, 8, rfl⟩
          · exact ⟨0, 0, 3, 4, 9, rfl⟩
          · exact ⟨0, 0, 4, 6, 8, rfl⟩
          · exact ⟨0, 1, 4, 6, 8, rfl⟩
          · exact ⟨0, 3, 4, 7, 7, rfl⟩
          · exact ⟨0, 2, 3, 4, 9, rfl⟩
          · exact ⟨0, 0, 0, 5, 9, rfl⟩
          · exact ⟨0, 0, 1, 5, 9, rfl⟩
          · exact ⟨0, 1, 1, 5, 9, rfl⟩
          · exact ⟨0, 0, 5, 7, 7, rfl⟩
          · exact ⟨0, 0, 0, 7, 8, rfl⟩
          · exact ⟨0, 0, 1, 7, 8, rfl⟩
          · exact ⟨0, 1, 1, 7, 8, rfl⟩
          · exact ⟨0, 2, 5, 7, 7, rfl⟩
        ·
          have _hlo : 208 ≤ n := by omega
          have _hhi : n ≤ 225 := by omega
          interval_cases n
          · exact ⟨0, 0, 2, 7, 8, rfl⟩
          · exact ⟨0, 1, 2, 7, 8, rfl⟩
          · exact ⟨0, 0, 3, 5, 9, rfl⟩
          · exact ⟨0, 0, 5, 6, 8, rfl⟩
          · exact ⟨0, 1, 5, 6, 8, rfl⟩
          · exact ⟨0, 3, 5, 7, 7, rfl⟩
          · exact ⟨0, 0, 3, 7, 8, rfl⟩
          · exact ⟨0, 1, 3, 7, 8, rfl⟩
          · exact ⟨0, 4, 4, 6, 8, rfl⟩
          · exact ⟨1, 4, 4, 6, 8, rfl⟩
          · exact ⟨0, 2, 3, 7, 8, rfl⟩
          · exact ⟨1, 2, 3, 7, 8, rfl⟩
          · exact ⟨0, 0, 0, 0, 10, rfl⟩
          · exact ⟨0, 0, 0, 1, 10, rfl⟩
          · exact ⟨0, 0, 1, 1, 10, rfl⟩
          · exact ⟨0, 1, 1, 1, 10, rfl⟩
          · exact ⟨0, 0, 0, 2, 10, rfl⟩
          · exact ⟨0, 0, 1, 2, 10, rfl⟩
    ·
      by_cases _hm_226_300 : n ≤ 263
      ·
        by_cases _hm_226_263 : n ≤ 244
        ·
          have _hlo : 226 ≤ n := by omega
          have _hhi : n ≤ 244 := by omega
          interval_cases n
          · exact ⟨0, 1, 1, 2, 10, rfl⟩
          · exact ⟨1, 1, 1, 2, 10, rfl⟩
          · exact ⟨0, 0, 2, 2, 10, rfl⟩
          · exact ⟨0, 1, 2, 2, 10, rfl⟩
          · exact ⟨0, 0, 0, 3, 10, rfl⟩
          · exact ⟨0, 0, 1, 3, 10, rfl⟩
          · exact ⟨0, 0, 6, 6, 8, rfl⟩
          · exact ⟨0, 1, 6, 6, 8, rfl⟩
          · exact ⟨0, 0, 2, 3, 10, rfl⟩
          · exact ⟨0, 0, 5, 5, 9, rfl⟩
          · exact ⟨0, 1, 5, 5, 9, rfl⟩
          · exact ⟨1, 1, 5, 5, 9, rfl⟩
          · exact ⟨0, 2, 2, 3, 10, rfl⟩
          · exact ⟨0, 0, 5, 7, 8, rfl⟩
          · exact ⟨0, 0, 0, 4, 10, rfl⟩
          · exact ⟨0, 0, 1, 4, 10, rfl⟩
          · exact ⟨0, 1, 1, 4, 10, rfl⟩
          · exact ⟨0, 2, 5, 7, 8, rfl⟩
          · exact ⟨0, 0, 2, 4, 10, rfl⟩
        ·
          have _hlo : 245 ≤ n := by omega
          have _hhi : n ≤ 263 := by omega
          interval_cases n
          · exact ⟨0, 1, 2, 4, 10, rfl⟩
          · exact ⟨0, 5, 5, 6, 8, rfl⟩
          · exact ⟨1, 5, 5, 6, 8, rfl⟩
          · exact ⟨0, 2, 2, 4, 10, rfl⟩
          · exact ⟨0, 0, 0, 7, 9, rfl⟩
          · exact ⟨0, 0, 1, 7, 9, rfl⟩
          · exact ⟨0, 1, 1, 7, 9, rfl⟩
          · exact ⟨0, 0, 7, 7, 7, rfl⟩
          · exact ⟨0, 0, 2, 7, 9, rfl⟩
          · exact ⟨0, 1, 2, 7, 9, rfl⟩
          · exact ⟨0, 0, 0, 5, 10, rfl⟩
          · exact ⟨0, 0, 1, 5, 10, rfl⟩
          · exact ⟨0, 1, 1, 5, 10, rfl⟩
          · exact ⟨1, 1, 1, 5, 10, rfl⟩
          · exact ⟨0, 0, 2, 5, 10, rfl⟩
          · exact ⟨0, 0, 4, 4, 10, rfl⟩
          · exact ⟨0, 1, 4, 4, 10, rfl⟩
          · exact ⟨0, 3, 7, 7, 7, rfl⟩
          · exact ⟨0, 2, 2, 5, 10, rfl⟩
      ·
        by_cases _hm_264_300 : n ≤ 282
        ·
          have _hlo : 264 ≤ n := by omega
          have _hhi : n ≤ 282 := by omega
          interval_cases n
          · exact ⟨0, 2, 4, 4, 10, rfl⟩
          · exact ⟨0, 0, 3, 5, 10, rfl⟩
          · exact ⟨0, 1, 3, 5, 10, rfl⟩
          · exact ⟨0, 5, 6, 6, 8, rfl⟩
          · exact ⟨1, 5, 6, 6, 8, rfl⟩
          · exact ⟨0, 0, 4, 7, 9, rfl⟩
          · exact ⟨0, 1, 4, 7, 9, rfl⟩
          · exact ⟨1, 1, 4, 7, 9, rfl⟩
          · exact ⟨0, 4, 7, 7, 7, rfl⟩
          · exact ⟨0, 2, 4, 7, 9, rfl⟩
          · exact ⟨0, 5, 5, 7, 8, rfl⟩
          · exact ⟨0, 0, 4, 5, 10, rfl⟩
          · exact ⟨0, 0, 0, 6, 10, rfl⟩
          · exact ⟨0, 0, 1, 6, 10, rfl⟩
          · exact ⟨0, 1, 1, 6, 10, rfl⟩
          · exact ⟨0, 2, 4, 5, 10, rfl⟩
          · exact ⟨0, 0, 2, 6, 10, rfl⟩
          · exact ⟨0, 1, 2, 6, 10, rfl⟩
          · exact ⟨1, 1, 2, 6, 10, rfl⟩
        ·
          have _hlo : 283 ≤ n := by omega
          have _hhi : n ≤ 300 := by omega
          interval_cases n
          · exact ⟨2, 2, 4, 5, 10, rfl⟩
          · exact ⟨0, 0, 5, 7, 9, rfl⟩
          · exact ⟨0, 0, 0, 8, 9, rfl⟩
          · exact ⟨0, 0, 0, 0, 11, rfl⟩
          · exact ⟨0, 0, 0, 1, 11, rfl⟩
          · exact ⟨0, 0, 1, 1, 11, rfl⟩
          · exact ⟨0, 0, 2, 8, 9, rfl⟩
          · exact ⟨0, 0, 0, 2, 11, rfl⟩
          · exact ⟨0, 0, 1, 2, 11, rfl⟩
          · exact ⟨0, 1, 1, 2, 11, rfl⟩
          · exact ⟨0, 2, 2, 8, 9, rfl⟩
          · exact ⟨0, 0, 2, 2, 11, rfl⟩
          · exact ⟨0, 0, 3, 8, 9, rfl⟩
          · exact ⟨0, 0, 0, 3, 11, rfl⟩
          · exact ⟨0, 0, 1, 3, 11, rfl⟩
          · exact ⟨0, 1, 1, 3, 11, rfl⟩
          · exact ⟨0, 2, 3, 8, 9, rfl⟩
          · exact ⟨0, 0, 2, 3, 11, rfl⟩
