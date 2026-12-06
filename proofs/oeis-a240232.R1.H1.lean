import OMAReductions.R_oeis_a240232_R1

theorem OMA.solution : OMA.R_oeis_a240232_R1.H1 := by
  intro p hhi hp
  by_cases _hm_0_300 : p ≤ 150
  ·
    by_cases _hm_0_150 : p ≤ 75
    ·
      by_cases _hm_0_75 : p ≤ 37
      ·
        by_cases _hm_0_37 : p ≤ 18
        ·
          have _hlo : 0 ≤ p := by omega
          have _hhi : p ≤ 18 := by omega
          interval_cases p
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨1, by decide, by norm_num, by norm_num⟩
          · exact ⟨2, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨4, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨4, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
        ·
          have _hlo : 19 ≤ p := by omega
          have _hhi : p ≤ 37 := by omega
          interval_cases p
          · exact ⟨12, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨12, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨4, by decide, by norm_num, by norm_num⟩
      ·
        by_cases _hm_38_75 : p ≤ 56
        ·
          have _hlo : 38 ≤ p := by omega
          have _hhi : p ≤ 56 := by omega
          interval_cases p
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨30, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨4, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
        ·
          have _hlo : 57 ≤ p := by omega
          have _hhi : p ≤ 75 := by omega
          interval_cases p
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨42, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨4, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨30, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
    ·
      by_cases _hm_76_150 : p ≤ 113
      ·
        by_cases _hm_76_113 : p ≤ 94
        ·
          have _hlo : 76 ≤ p := by omega
          have _hhi : p ≤ 94 := by omega
          interval_cases p
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨10, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨24, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨12, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
        ·
          have _hlo : 95 ≤ p := by omega
          have _hhi : p ≤ 113 := by omega
          interval_cases p
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨4, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨24, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨18, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨36, by decide, by norm_num, by norm_num⟩
      ·
        by_cases _hm_114_150 : p ≤ 132
        ·
          have _hlo : 114 ≤ p := by omega
          have _hhi : p ≤ 132 := by omega
          interval_cases p
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨10, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
        ·
          have _hlo : 133 ≤ p := by omega
          have _hhi : p ≤ 150 := by omega
          interval_cases p
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨12, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨10, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨30, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
  ·
    by_cases _hm_151_300 : p ≤ 225
    ·
      by_cases _hm_151_225 : p ≤ 188
      ·
        by_cases _hm_151_188 : p ≤ 169
        ·
          have _hlo : 151 ≤ p := by omega
          have _hhi : p ≤ 169 := by omega
          interval_cases p
          · exact ⟨30, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨4, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨12, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
        ·
          have _hlo : 170 ≤ p := by omega
          have _hhi : p ≤ 188 := by omega
          interval_cases p
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨54, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨18, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨10, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
      ·
        by_cases _hm_189_225 : p ≤ 207
        ·
          have _hlo : 189 ≤ p := by omega
          have _hhi : p ≤ 207 := by omega
          interval_cases p
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨30, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨28, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
        ·
          have _hlo : 208 ≤ p := by omega
          have _hhi : p ≤ 225 := by omega
          interval_cases p
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨16, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨4, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
    ·
      by_cases _hm_226_300 : p ≤ 263
      ·
        by_cases _hm_226_263 : p ≤ 244
        ·
          have _hlo : 226 ≤ p := by omega
          have _hhi : p ≤ 244 := by omega
          interval_cases p
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨12, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨12, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨66, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
        ·
          have _hlo : 245 ≤ p := by omega
          have _hhi : p ≤ 263 := by omega
          interval_cases p
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨30, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨18, by decide, by norm_num, by norm_num⟩
      ·
        by_cases _hm_264_300 : p ≤ 282
        ·
          have _hlo : 264 ≤ p := by omega
          have _hhi : p ≤ 282 := by omega
          interval_cases p
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨78, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact ⟨6, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨4, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨30, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
        ·
          have _hlo : 283 ≤ p := by omega
          have _hhi : p ≤ 300 := by omega
          interval_cases p
          · exact ⟨10, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact ⟨18, by decide, by norm_num, by norm_num⟩
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
          · exact absurd hp (by norm_num)
