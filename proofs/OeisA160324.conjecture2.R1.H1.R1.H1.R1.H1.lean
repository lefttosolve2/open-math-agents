import OMAReductions.R_OeisA160324_conjecture2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R1.H1 := by
  intro n hhi
  by_cases _hm_0_999 : n ≤ 499
  ·
    by_cases _hm_0_499 : n ≤ 249
    ·
      by_cases _hm_0_249 : n ≤ 124
      ·
        by_cases _hm_0_124 : n ≤ 62
        ·
          by_cases _hm_0_62 : n ≤ 31
          ·
            by_cases _hm_0_31 : n ≤ 15
            ·
              have _hlo : 0 ≤ n := by omega
              have _hhi : n ≤ 15 := by omega
              interval_cases n
              · exact ⟨0, 0, 0, rfl⟩
              · exact ⟨0, 0, 1, rfl⟩
              · exact ⟨0, 1, 1, rfl⟩
              · exact ⟨1, 1, 1, rfl⟩
              · exact ⟨2, 0, 0, rfl⟩
              · exact ⟨0, 2, 0, rfl⟩
              · exact ⟨0, 0, 2, rfl⟩
              · exact ⟨0, 1, 2, rfl⟩
              · exact ⟨1, 1, 2, rfl⟩
              · exact ⟨2, 2, 0, rfl⟩
              · exact ⟨2, 0, 2, rfl⟩
              · exact ⟨0, 2, 2, rfl⟩
              · exact ⟨0, 3, 0, rfl⟩
              · exact ⟨0, 3, 1, rfl⟩
              · exact ⟨1, 3, 1, rfl⟩
              · exact ⟨0, 0, 3, rfl⟩
            ·
              have _hlo : 16 ≤ n := by omega
              have _hhi : n ≤ 31 := by omega
              interval_cases n
              · exact ⟨0, 1, 3, rfl⟩
              · exact ⟨1, 1, 3, rfl⟩
              · exact ⟨0, 3, 2, rfl⟩
              · exact ⟨1, 3, 2, rfl⟩
              · exact ⟨0, 2, 3, rfl⟩
              · exact ⟨1, 2, 3, rfl⟩
              · exact ⟨0, 4, 0, rfl⟩
              · exact ⟨0, 4, 1, rfl⟩
              · exact ⟨1, 4, 1, rfl⟩
              · exact ⟨3, 1, 3, rfl⟩
              · exact ⟨2, 4, 0, rfl⟩
              · exact ⟨0, 3, 3, rfl⟩
              · exact ⟨0, 0, 4, rfl⟩
              · exact ⟨0, 1, 4, rfl⟩
              · exact ⟨1, 1, 4, rfl⟩
              · exact ⟨2, 3, 3, rfl⟩
          ·
            by_cases _hm_32_62 : n ≤ 47
            ·
              have _hlo : 32 ≤ n := by omega
              have _hhi : n ≤ 47 := by omega
              interval_cases n
              · exact ⟨2, 0, 4, rfl⟩
              · exact ⟨0, 2, 4, rfl⟩
              · exact ⟨1, 2, 4, rfl⟩
              · exact ⟨0, 5, 0, rfl⟩
              · exact ⟨0, 5, 1, rfl⟩
              · exact ⟨0, 4, 3, rfl⟩
              · exact ⟨1, 4, 3, rfl⟩
              · exact ⟨2, 5, 0, rfl⟩
              · exact ⟨0, 3, 4, rfl⟩
              · exact ⟨0, 5, 2, rfl⟩
              · exact ⟨1, 5, 2, rfl⟩
              · exact ⟨4, 3, 3, rfl⟩
              · exact ⟨2, 3, 4, rfl⟩
              · exact ⟨0, 0, 5, rfl⟩
              · exact ⟨0, 1, 5, rfl⟩
              · exact ⟨1, 1, 5, rfl⟩
            ·
              have _hlo : 48 ≤ n := by omega
              have _hhi : n ≤ 62 := by omega
              interval_cases n
              · exact ⟨5, 4, 1, rfl⟩
              · exact ⟨2, 0, 5, rfl⟩
              · exact ⟨0, 2, 5, rfl⟩
              · exact ⟨0, 6, 0, rfl⟩
              · exact ⟨0, 6, 1, rfl⟩
              · exact ⟨1, 6, 1, rfl⟩
              · exact ⟨2, 2, 5, rfl⟩
              · exact ⟨2, 6, 0, rfl⟩
              · exact ⟨2, 6, 1, rfl⟩
              · exact ⟨0, 3, 5, rfl⟩
              · exact ⟨1, 3, 5, rfl⟩
              · exact ⟨3, 2, 5, rfl⟩
              · exact ⟨3, 6, 0, rfl⟩
              · exact ⟨2, 3, 5, rfl⟩
              · exact ⟨4, 1, 5, rfl⟩
        ·
          by_cases _hm_63_124 : n ≤ 93
          ·
            by_cases _hm_63_93 : n ≤ 78
            ·
              have _hlo : 63 ≤ n := by omega
              have _hhi : n ≤ 78 := by omega
              interval_cases n
              · exact ⟨0, 5, 4, rfl⟩
              · exact ⟨1, 5, 4, rfl⟩
              · exact ⟨5, 3, 4, rfl⟩
              · exact ⟨0, 0, 6, rfl⟩
              · exact ⟨0, 1, 6, rfl⟩
              · exact ⟨1, 1, 6, rfl⟩
              · exact ⟨6, 2, 4, rfl⟩
              · exact ⟨0, 7, 0, rfl⟩
              · exact ⟨0, 2, 6, rfl⟩
              · exact ⟨1, 2, 6, rfl⟩
              · exact ⟨4, 3, 5, rfl⟩
              · exact ⟨2, 7, 0, rfl⟩
              · exact ⟨2, 2, 6, rfl⟩
              · exact ⟨0, 7, 2, rfl⟩
              · exact ⟨1, 7, 2, rfl⟩
              · exact ⟨0, 3, 6, rfl⟩
            ·
              have _hlo : 79 ≤ n := by omega
              have _hhi : n ≤ 93 := by omega
              interval_cases n
              · exact ⟨0, 6, 4, rfl⟩
              · exact ⟨0, 5, 5, rfl⟩
              · exact ⟨1, 5, 5, rfl⟩
              · exact ⟨2, 3, 6, rfl⟩
              · exact ⟨2, 6, 4, rfl⟩
              · exact ⟨2, 5, 5, rfl⟩
              · exact ⟨0, 7, 3, rfl⟩
              · exact ⟨1, 7, 3, rfl⟩
              · exact ⟨3, 3, 6, rfl⟩
              · exact ⟨0, 4, 6, rfl⟩
              · exact ⟨1, 4, 6, rfl⟩
              · exact ⟨7, 5, 2, rfl⟩
              · exact ⟨0, 0, 7, rfl⟩
              · exact ⟨0, 1, 7, rfl⟩
              · exact ⟨0, 8, 1, rfl⟩
          ·
            by_cases _hm_94_124 : n ≤ 109
            ·
              have _hlo : 94 ≤ n := by omega
              have _hhi : n ≤ 109 := by omega
              interval_cases n
              · exact ⟨1, 8, 1, rfl⟩
              · exact ⟨2, 0, 7, rfl⟩
              · exact ⟨0, 2, 7, rfl⟩
              · exact ⟨1, 2, 7, rfl⟩
              · exact ⟨0, 7, 4, rfl⟩
              · exact ⟨1, 7, 4, rfl⟩
              · exact ⟨2, 2, 7, rfl⟩
              · exact ⟨0, 5, 6, rfl⟩
              · exact ⟨1, 5, 6, rfl⟩
              · exact ⟨0, 3, 7, rfl⟩
              · exact ⟨1, 3, 7, rfl⟩
              · exact ⟨2, 5, 6, rfl⟩
              · exact ⟨6, 7, 0, rfl⟩
              · exact ⟨0, 8, 3, rfl⟩
              · exact ⟨1, 8, 3, rfl⟩
              · exact ⟨4, 8, 1, rfl⟩
            ·
              have _hlo : 110 ≤ n := by omega
              have _hhi : n ≤ 124 := by omega
              interval_cases n
              · exact ⟨3, 5, 6, rfl⟩
              · exact ⟨2, 8, 3, rfl⟩
              · exact ⟨3, 3, 7, rfl⟩
              · exact ⟨0, 4, 7, rfl⟩
              · exact ⟨1, 4, 7, rfl⟩
              · exact ⟨0, 7, 5, rfl⟩
              · exact ⟨1, 7, 5, rfl⟩
              · exact ⟨0, 6, 6, rfl⟩
              · exact ⟨0, 9, 1, rfl⟩
              · exact ⟨1, 9, 1, rfl⟩
              · exact ⟨0, 0, 8, rfl⟩
              · exact ⟨0, 1, 8, rfl⟩
              · exact ⟨1, 1, 8, rfl⟩
              · exact ⟨0, 9, 2, rfl⟩
              · exact ⟨1, 9, 2, rfl⟩
      ·
        by_cases _hm_125_249 : n ≤ 187
        ·
          by_cases _hm_125_187 : n ≤ 156
          ·
            by_cases _hm_125_156 : n ≤ 140
            ·
              have _hlo : 125 ≤ n := by omega
              have _hhi : n ≤ 140 := by omega
              interval_cases n
              · exact ⟨0, 2, 8, rfl⟩
              · exact ⟨0, 5, 7, rfl⟩
              · exact ⟨1, 5, 7, rfl⟩
              · exact ⟨5, 3, 7, rfl⟩
              · exact ⟨2, 2, 8, rfl⟩
              · exact ⟨2, 5, 7, rfl⟩
              · exact ⟨4, 7, 5, rfl⟩
              · exact ⟨0, 3, 8, rfl⟩
              · exact ⟨1, 3, 8, rfl⟩
              · exact ⟨3, 2, 8, rfl⟩
              · exact ⟨3, 5, 7, rfl⟩
              · exact ⟨0, 7, 6, rfl⟩
              · exact ⟨0, 8, 5, rfl⟩
              · exact ⟨1, 8, 5, rfl⟩
              · exact ⟨4, 9, 2, rfl⟩
              · exact ⟨2, 7, 6, rfl⟩
            ·
              have _hlo : 141 ≤ n := by omega
              have _hhi : n ≤ 156 := by omega
              interval_cases n
              · exact ⟨2, 8, 5, rfl⟩
              · exact ⟨0, 4, 8, rfl⟩
              · exact ⟨1, 4, 8, rfl⟩
              · exact ⟨8, 5, 5, rfl⟩
              · exact ⟨0, 9, 4, rfl⟩
              · exact ⟨0, 10, 1, rfl⟩
              · exact ⟨1, 10, 1, rfl⟩
              · exact ⟨4, 3, 8, rfl⟩
              · exact ⟨2, 9, 4, rfl⟩
              · exact ⟨2, 10, 1, rfl⟩
              · exact ⟨0, 10, 2, rfl⟩
              · exact ⟨1, 10, 2, rfl⟩
              · exact ⟨0, 0, 9, rfl⟩
              · exact ⟨0, 1, 9, rfl⟩
              · exact ⟨0, 5, 8, rfl⟩
              · exact ⟨1, 5, 8, rfl⟩
          ·
            by_cases _hm_157_187 : n ≤ 172
            ·
              have _hlo : 157 ≤ n := by omega
              have _hhi : n ≤ 172 := by omega
              interval_cases n
              · exact ⟨2, 0, 9, rfl⟩
              · exact ⟨0, 2, 9, rfl⟩
              · exact ⟨1, 2, 9, rfl⟩
              · exact ⟨0, 10, 3, rfl⟩
              · exact ⟨0, 7, 7, rfl⟩
              · exact ⟨0, 9, 5, rfl⟩
              · exact ⟨1, 9, 5, rfl⟩
              · exact ⟨2, 10, 3, rfl⟩
              · exact ⟨0, 3, 9, rfl⟩
              · exact ⟨1, 3, 9, rfl⟩
              · exact ⟨3, 2, 9, rfl⟩
              · exact ⟨6, 3, 8, rfl⟩
              · exact ⟨2, 3, 9, rfl⟩
              · exact ⟨3, 7, 7, rfl⟩
              · exact ⟨0, 6, 8, rfl⟩
              · exact ⟨1, 6, 8, rfl⟩
            ·
              have _hlo : 173 ≤ n := by omega
              have _hhi : n ≤ 187 := by omega
              interval_cases n
              · exact ⟨0, 10, 4, rfl⟩
              · exact ⟨1, 10, 4, rfl⟩
              · exact ⟨0, 4, 9, rfl⟩
              · exact ⟨0, 11, 0, rfl⟩
              · exact ⟨0, 11, 1, rfl⟩
              · exact ⟨1, 11, 1, rfl⟩
              · exact ⟨2, 4, 9, rfl⟩
              · exact ⟨2, 11, 0, rfl⟩
              · exact ⟨2, 11, 1, rfl⟩
              · exact ⟨0, 11, 2, rfl⟩
              · exact ⟨0, 8, 7, rfl⟩
              · exact ⟨1, 8, 7, rfl⟩
              · exact ⟨3, 11, 0, rfl⟩
              · exact ⟨2, 11, 2, rfl⟩
              · exact ⟨2, 8, 7, rfl⟩
        ·
          by_cases _hm_188_249 : n ≤ 218
          ·
            by_cases _hm_188_218 : n ≤ 203
            ·
              have _hlo : 188 ≤ n := by omega
              have _hhi : n ≤ 203 := by omega
              interval_cases n
              · exact ⟨0, 5, 9, rfl⟩
              · exact ⟨1, 5, 9, rfl⟩
              · exact ⟨0, 0, 10, rfl⟩
              · exact ⟨0, 1, 10, rfl⟩
              · exact ⟨1, 1, 10, rfl⟩
              · exact ⟨4, 11, 1, rfl⟩
              · exact ⟨2, 0, 10, rfl⟩
              · exact ⟨0, 2, 10, rfl⟩
              · exact ⟨1, 2, 10, rfl⟩
              · exact ⟨3, 5, 9, rfl⟩
              · exact ⟨4, 11, 2, rfl⟩
              · exact ⟨2, 2, 10, rfl⟩
              · exact ⟨3, 1, 10, rfl⟩
              · exact ⟨5, 11, 0, rfl⟩
              · exact ⟨0, 3, 10, rfl⟩
              · exact ⟨1, 3, 10, rfl⟩
            ·
              have _hlo : 204 ≤ n := by omega
              have _hhi : n ≤ 218 := by omega
              interval_cases n
              · exact ⟨0, 6, 9, rfl⟩
              · exact ⟨1, 6, 9, rfl⟩
              · exact ⟨2, 3, 10, rfl⟩
              · exact ⟨4, 1, 10, rfl⟩
              · exact ⟨0, 9, 7, rfl⟩
              · exact ⟨1, 9, 7, rfl⟩
              · exact ⟨0, 12, 0, rfl⟩
              · exact ⟨0, 10, 6, rfl⟩
              · exact ⟨0, 4, 10, rfl⟩
              · exact ⟨1, 4, 10, rfl⟩
              · exact ⟨2, 12, 0, rfl⟩
              · exact ⟨2, 10, 6, rfl⟩
              · exact ⟨0, 12, 2, rfl⟩
              · exact ⟨1, 12, 2, rfl⟩
              · exact ⟨4, 3, 10, rfl⟩
          ·
            by_cases _hm_219_249 : n ≤ 234
            ·
              have _hlo : 219 ≤ n := by omega
              have _hhi : n ≤ 234 := by omega
              interval_cases n
              · exact ⟨3, 12, 0, rfl⟩
              · exact ⟨2, 12, 2, rfl⟩
              · exact ⟨0, 11, 5, rfl⟩
              · exact ⟨1, 11, 5, rfl⟩
              · exact ⟨0, 7, 9, rfl⟩
              · exact ⟨1, 7, 9, rfl⟩
              · exact ⟨0, 5, 10, rfl⟩
              · exact ⟨1, 5, 10, rfl⟩
              · exact ⟨2, 7, 9, rfl⟩
              · exact ⟨4, 4, 10, rfl⟩
              · exact ⟨2, 5, 10, rfl⟩
              · exact ⟨3, 11, 5, rfl⟩
              · exact ⟨0, 0, 11, rfl⟩
              · exact ⟨0, 1, 11, rfl⟩
              · exact ⟨1, 1, 11, rfl⟩
              · exact ⟨3, 5, 10, rfl⟩
            ·
              have _hlo : 235 ≤ n := by omega
              have _hhi : n ≤ 249 := by omega
              interval_cases n
              · exact ⟨2, 0, 11, rfl⟩
              · exact ⟨0, 2, 11, rfl⟩
              · exact ⟨0, 9, 8, rfl⟩
              · exact ⟨0, 12, 4, rfl⟩
              · exact ⟨1, 12, 4, rfl⟩
              · exact ⟨2, 2, 11, rfl⟩
              · exact ⟨0, 6, 10, rfl⟩
              · exact ⟨0, 11, 6, rfl⟩
              · exact ⟨0, 3, 11, rfl⟩
              · exact ⟨1, 3, 11, rfl⟩
              · exact ⟨0, 8, 9, rfl⟩
              · exact ⟨1, 8, 9, rfl⟩
              · exact ⟨0, 13, 0, rfl⟩
              · exact ⟨0, 13, 1, rfl⟩
              · exact ⟨1, 13, 1, rfl⟩
    ·
      by_cases _hm_250_499 : n ≤ 374
      ·
        by_cases _hm_250_374 : n ≤ 312
        ·
          by_cases _hm_250_312 : n ≤ 281
          ·
            by_cases _hm_250_281 : n ≤ 265
            ·
              have _hlo : 250 ≤ n := by omega
              have _hhi : n ≤ 265 := by omega
              interval_cases n
              · exact ⟨3, 6, 10, rfl⟩
              · exact ⟨2, 13, 0, rfl⟩
              · exact ⟨2, 13, 1, rfl⟩
              · exact ⟨0, 4, 11, rfl⟩
              · exact ⟨1, 4, 11, rfl⟩
              · exact ⟨0, 12, 5, rfl⟩
              · exact ⟨1, 12, 5, rfl⟩
              · exact ⟨2, 4, 11, rfl⟩
              · exact ⟨4, 11, 6, rfl⟩
              · exact ⟨2, 12, 5, rfl⟩
              · exact ⟨0, 7, 10, rfl⟩
              · exact ⟨1, 7, 10, rfl⟩
              · exact ⟨0, 13, 3, rfl⟩
              · exact ⟨1, 13, 3, rfl⟩
              · exact ⟨2, 7, 10, rfl⟩
              · exact ⟨0, 10, 8, rfl⟩
            ·
              have _hlo : 266 ≤ n := by omega
              have _hhi : n ≤ 281 := by omega
              interval_cases n
              · exact ⟨0, 5, 11, rfl⟩
              · exact ⟨0, 11, 7, rfl⟩
              · exact ⟨1, 11, 7, rfl⟩
              · exact ⟨2, 10, 8, rfl⟩
              · exact ⟨0, 9, 9, rfl⟩
              · exact ⟨1, 9, 9, rfl⟩
              · exact ⟨5, 13, 0, rfl⟩
              · exact ⟨5, 13, 1, rfl⟩
              · exact ⟨2, 9, 9, rfl⟩
              · exact ⟨0, 13, 4, rfl⟩
              · exact ⟨0, 0, 12, rfl⟩
              · exact ⟨0, 1, 12, rfl⟩
              · exact ⟨1, 1, 12, rfl⟩
              · exact ⟨2, 13, 4, rfl⟩
              · exact ⟨2, 0, 12, rfl⟩
              · exact ⟨0, 2, 12, rfl⟩
          ·
            by_cases _hm_282_312 : n ≤ 297
            ·
              have _hlo : 282 ≤ n := by omega
              have _hhi : n ≤ 297 := by omega
              interval_cases n
              · exact ⟨0, 6, 11, rfl⟩
              · exact ⟨1, 6, 11, rfl⟩
              · exact ⟨3, 13, 4, rfl⟩
              · exact ⟨2, 2, 12, rfl⟩
              · exact ⟨2, 6, 11, rfl⟩
              · exact ⟨0, 14, 0, rfl⟩
              · exact ⟨0, 3, 12, rfl⟩
              · exact ⟨1, 3, 12, rfl⟩
              · exact ⟨3, 2, 12, rfl⟩
              · exact ⟨2, 14, 0, rfl⟩
              · exact ⟨0, 13, 5, rfl⟩
              · exact ⟨0, 14, 2, rfl⟩
              · exact ⟨1, 14, 2, rfl⟩
              · exact ⟨5, 9, 9, rfl⟩
              · exact ⟨0, 11, 8, rfl⟩
              · exact ⟨1, 11, 8, rfl⟩
            ·
              have _hlo : 298 ≤ n := by omega
              have _hhi : n ≤ 312 := by omega
              interval_cases n
              · exact ⟨0, 4, 12, rfl⟩
              · exact ⟨1, 4, 12, rfl⟩
              · exact ⟨2, 11, 8, rfl⟩
              · exact ⟨0, 7, 11, rfl⟩
              · exact ⟨0, 14, 3, rfl⟩
              · exact ⟨1, 14, 3, rfl⟩
              · exact ⟨4, 3, 12, rfl⟩
              · exact ⟨2, 7, 11, rfl⟩
              · exact ⟨2, 14, 3, rfl⟩
              · exact ⟨0, 9, 10, rfl⟩
              · exact ⟨1, 9, 10, rfl⟩
              · exact ⟨4, 14, 2, rfl⟩
              · exact ⟨3, 7, 11, rfl⟩
              · exact ⟨0, 5, 12, rfl⟩
              · exact ⟨1, 5, 12, rfl⟩
        ·
          by_cases _hm_313_374 : n ≤ 343
          ·
            by_cases _hm_313_343 : n ≤ 328
            ·
              have _hlo : 313 ≤ n := by omega
              have _hhi : n ≤ 328 := by omega
              interval_cases n
              · exact ⟨0, 13, 6, rfl⟩
              · exact ⟨1, 13, 6, rfl⟩
              · exact ⟨0, 14, 4, rfl⟩
              · exact ⟨1, 14, 4, rfl⟩
              · exact ⟨2, 13, 6, rfl⟩
              · exact ⟨4, 14, 3, rfl⟩
              · exact ⟨2, 14, 4, rfl⟩
              · exact ⟨3, 5, 12, rfl⟩
              · exact ⟨5, 11, 8, rfl⟩
              · exact ⟨3, 13, 6, rfl⟩
              · exact ⟨0, 8, 11, rfl⟩
              · exact ⟨1, 8, 11, rfl⟩
              · exact ⟨0, 0, 13, rfl⟩
              · exact ⟨0, 1, 13, rfl⟩
              · exact ⟨0, 6, 12, rfl⟩
              · exact ⟨1, 6, 12, rfl⟩
            ·
              have _hlo : 329 ≤ n := by omega
              have _hhi : n ≤ 343 := by omega
              interval_cases n
              · exact ⟨0, 11, 9, rfl⟩
              · exact ⟨0, 2, 13, rfl⟩
              · exact ⟨0, 15, 1, rfl⟩
              · exact ⟨0, 14, 5, rfl⟩
              · exact ⟨1, 14, 5, rfl⟩
              · exact ⟨2, 2, 13, rfl⟩
              · exact ⟨0, 10, 10, rfl⟩
              · exact ⟨0, 15, 2, rfl⟩
              · exact ⟨0, 3, 13, rfl⟩
              · exact ⟨0, 13, 7, rfl⟩
              · exact ⟨1, 13, 7, rfl⟩
              · exact ⟨2, 15, 2, rfl⟩
              · exact ⟨2, 3, 13, rfl⟩
              · exact ⟨2, 13, 7, rfl⟩
              · exact ⟨4, 6, 12, rfl⟩
          ·
            by_cases _hm_344_374 : n ≤ 359
            ·
              have _hlo : 344 ≤ n := by omega
              have _hhi : n ≤ 359 := by omega
              interval_cases n
              · exact ⟨3, 10, 10, rfl⟩
              · exact ⟨0, 15, 3, rfl⟩
              · exact ⟨0, 7, 12, rfl⟩
              · exact ⟨0, 4, 13, rfl⟩
              · exact ⟨0, 9, 11, rfl⟩
              · exact ⟨1, 9, 11, rfl⟩
              · exact ⟨2, 7, 12, rfl⟩
              · exact ⟨2, 4, 13, rfl⟩
              · exact ⟨2, 9, 11, rfl⟩
              · exact ⟨0, 14, 6, rfl⟩
              · exact ⟨1, 14, 6, rfl⟩
              · exact ⟨3, 7, 12, rfl⟩
              · exact ⟨3, 4, 13, rfl⟩
              · exact ⟨2, 14, 6, rfl⟩
              · exact ⟨0, 15, 4, rfl⟩
              · exact ⟨1, 15, 4, rfl⟩
            ·
              have _hlo : 360 ≤ n := by omega
              have _hhi : n ≤ 374 := by omega
              interval_cases n
              · exact ⟨0, 5, 13, rfl⟩
              · exact ⟨1, 5, 13, rfl⟩
              · exact ⟨2, 15, 4, rfl⟩
              · exact ⟨0, 12, 9, rfl⟩
              · exact ⟨1, 12, 9, rfl⟩
              · exact ⟨6, 11, 9, rfl⟩
              · exact ⟨0, 11, 10, rfl⟩
              · exact ⟨0, 13, 8, rfl⟩
              · exact ⟨0, 8, 12, rfl⟩
              · exact ⟨1, 8, 12, rfl⟩
              · exact ⟨2, 11, 10, rfl⟩
              · exact ⟨2, 13, 8, rfl⟩
              · exact ⟨2, 8, 12, rfl⟩
              · exact ⟨5, 9, 11, rfl⟩
              · exact ⟨4, 15, 4, rfl⟩
      ·
        by_cases _hm_375_499 : n ≤ 437
        ·
          by_cases _hm_375_437 : n ≤ 406
          ·
            by_cases _hm_375_406 : n ≤ 390
            ·
              have _hlo : 375 ≤ n := by omega
              have _hhi : n ≤ 390 := by omega
              interval_cases n
              · exact ⟨0, 15, 5, rfl⟩
              · exact ⟨0, 6, 13, rfl⟩
              · exact ⟨0, 16, 1, rfl⟩
              · exact ⟨0, 0, 14, rfl⟩
              · exact ⟨0, 1, 14, rfl⟩
              · exact ⟨1, 1, 14, rfl⟩
              · exact ⟨2, 16, 1, rfl⟩
              · exact ⟨0, 16, 2, rfl⟩
              · exact ⟨0, 2, 14, rfl⟩
              · exact ⟨1, 2, 14, rfl⟩
              · exact ⟨3, 6, 13, rfl⟩
              · exact ⟨2, 16, 2, rfl⟩
              · exact ⟨2, 2, 14, rfl⟩
              · exact ⟨3, 1, 14, rfl⟩
              · exact ⟨6, 14, 6, rfl⟩
              · exact ⟨0, 3, 14, rfl⟩
            ·
              have _hlo : 391 ≤ n := by omega
              have _hhi : n ≤ 406 := by omega
              interval_cases n
              · exact ⟨0, 16, 3, rfl⟩
              · exact ⟨1, 16, 3, rfl⟩
              · exact ⟨0, 9, 12, rfl⟩
              · exact ⟨1, 9, 12, rfl⟩
              · exact ⟨0, 7, 13, rfl⟩
              · exact ⟨0, 15, 6, rfl⟩
              · exact ⟨1, 15, 6, rfl⟩
              · exact ⟨4, 16, 2, rfl⟩
              · exact ⟨2, 7, 13, rfl⟩
              · exact ⟨0, 4, 14, rfl⟩
              · exact ⟨1, 4, 14, rfl⟩
              · exact ⟨3, 9, 12, rfl⟩
              · exact ⟨5, 0, 14, rfl⟩
              · exact ⟨0, 16, 4, rfl⟩
              · exact ⟨1, 16, 4, rfl⟩
              · exact ⟨4, 3, 14, rfl⟩
          ·
            by_cases _hm_407_437 : n ≤ 422
            ·
              have _hlo : 407 ≤ n := by omega
              have _hhi : n ≤ 422 := by omega
              interval_cases n
              · exact ⟨0, 11, 11, rfl⟩
              · exact ⟨1, 11, 11, rfl⟩
              · exact ⟨3, 4, 14, rfl⟩
              · exact ⟨8, 7, 12, rfl⟩
              · exact ⟨2, 11, 11, rfl⟩
              · exact ⟨4, 15, 6, rfl⟩
              · exact ⟨0, 5, 14, rfl⟩
              · exact ⟨1, 5, 14, rfl⟩
              · exact ⟨5, 3, 14, rfl⟩
              · exact ⟨3, 11, 11, rfl⟩
              · exact ⟨0, 8, 13, rfl⟩
              · exact ⟨1, 8, 13, rfl⟩
              · exact ⟨6, 2, 14, rfl⟩
              · exact ⟨4, 16, 4, rfl⟩
              · exact ⟨0, 10, 12, rfl⟩
              · exact ⟨1, 10, 12, rfl⟩
            ·
              have _hlo : 423 ≤ n := by omega
              have _hhi : n ≤ 437 := by omega
              interval_cases n
              · exact ⟨4, 11, 11, rfl⟩
              · exact ⟨7, 15, 5, rfl⟩
              · exact ⟨0, 17, 0, rfl⟩
              · exact ⟨0, 17, 1, rfl⟩
              · exact ⟨1, 17, 1, rfl⟩
              · exact ⟨7, 1, 14, rfl⟩
              · exact ⟨0, 6, 14, rfl⟩
              · exact ⟨1, 6, 14, rfl⟩
              · exact ⟨0, 17, 2, rfl⟩
              · exact ⟨1, 17, 2, rfl⟩
              · exact ⟨2, 6, 14, rfl⟩
              · exact ⟨3, 17, 0, rfl⟩
              · exact ⟨0, 0, 15, rfl⟩
              · exact ⟨0, 1, 15, rfl⟩
              · exact ⟨0, 13, 10, rfl⟩
        ·
          by_cases _hm_438_499 : n ≤ 468
          ·
            by_cases _hm_438_468 : n ≤ 453
            ·
              have _hlo : 438 ≤ n := by omega
              have _hhi : n ≤ 453 := by omega
              interval_cases n
              · exact ⟨1, 13, 10, rfl⟩
              · exact ⟨2, 0, 15, rfl⟩
              · exact ⟨0, 2, 15, rfl⟩
              · exact ⟨0, 12, 11, rfl⟩
              · exact ⟨0, 9, 13, rfl⟩
              · exact ⟨1, 9, 13, rfl⟩
              · exact ⟨2, 2, 15, rfl⟩
              · exact ⟨2, 12, 11, rfl⟩
              · exact ⟨2, 9, 13, rfl⟩
              · exact ⟨0, 3, 15, rfl⟩
              · exact ⟨0, 7, 14, rfl⟩
              · exact ⟨1, 7, 14, rfl⟩
              · exact ⟨0, 15, 8, rfl⟩
              · exact ⟨1, 15, 8, rfl⟩
              · exact ⟨0, 11, 12, rfl⟩
              · exact ⟨0, 17, 4, rfl⟩
            ·
              have _hlo : 454 ≤ n := by omega
              have _hhi : n ≤ 468 := by omega
              interval_cases n
              · exact ⟨1, 17, 4, rfl⟩
              · exact ⟨8, 16, 3, rfl⟩
              · exact ⟨2, 11, 12, rfl⟩
              · exact ⟨0, 4, 15, rfl⟩
              · exact ⟨1, 4, 15, rfl⟩
              · exact ⟨3, 15, 8, rfl⟩
              · exact ⟨5, 0, 15, rfl⟩
              · exact ⟨2, 4, 15, rfl⟩
              · exact ⟨3, 17, 4, rfl⟩
              · exact ⟨4, 3, 15, rfl⟩
              · exact ⟨4, 7, 14, rfl⟩
              · exact ⟨5, 2, 15, rfl⟩
              · exact ⟨3, 4, 15, rfl⟩
              · exact ⟨0, 16, 7, rfl⟩
              · exact ⟨1, 16, 7, rfl⟩
          ·
            by_cases _hm_469_499 : n ≤ 484
            ·
              have _hlo : 469 ≤ n := by omega
              have _hhi : n ≤ 484 := by omega
              interval_cases n
              · exact ⟨4, 17, 4, rfl⟩
              · exact ⟨0, 5, 15, rfl⟩
              · exact ⟨1, 5, 15, rfl⟩
              · exact ⟨5, 3, 15, rfl⟩
              · exact ⟨4, 4, 15, rfl⟩
              · exact ⟨2, 5, 15, rfl⟩
              · exact ⟨5, 15, 8, rfl⟩
              · exact ⟨3, 16, 7, rfl⟩
              · exact ⟨0, 14, 10, rfl⟩
              · exact ⟨0, 13, 11, rfl⟩
              · exact ⟨1, 13, 11, rfl⟩
              · exact ⟨7, 17, 2, rfl⟩
              · exact ⟨2, 14, 10, rfl⟩
              · exact ⟨2, 13, 11, rfl⟩
              · exact ⟨0, 15, 9, rfl⟩
              · exact ⟨1, 15, 9, rfl⟩
            ·
              have _hlo : 485 ≤ n := by omega
              have _hhi : n ≤ 499 := by omega
              interval_cases n
              · exact ⟨7, 1, 15, rfl⟩
              · exact ⟨0, 6, 15, rfl⟩
              · exact ⟨1, 6, 15, rfl⟩
              · exact ⟨6, 11, 12, rfl⟩
              · exact ⟨6, 17, 4, rfl⟩
              · exact ⟨2, 6, 15, rfl⟩
              · exact ⟨0, 17, 6, rfl⟩
              · exact ⟨0, 18, 3, rfl⟩
              · exact ⟨1, 18, 3, rfl⟩
              · exact ⟨4, 13, 11, rfl⟩
              · exact ⟨0, 9, 14, rfl⟩
              · exact ⟨0, 0, 16, rfl⟩
              · exact ⟨0, 1, 16, rfl⟩
              · exact ⟨1, 1, 16, rfl⟩
              · exact ⟨2, 9, 14, rfl⟩
  ·
    by_cases _hm_500_999 : n ≤ 749
    ·
      by_cases _hm_500_749 : n ≤ 624
      ·
        by_cases _hm_500_624 : n ≤ 562
        ·
          by_cases _hm_500_562 : n ≤ 531
          ·
            by_cases _hm_500_531 : n ≤ 515
            ·
              have _hlo : 500 ≤ n := by omega
              have _hhi : n ≤ 515 := by omega
              interval_cases n
              · exact ⟨2, 0, 16, rfl⟩
              · exact ⟨0, 2, 16, rfl⟩
              · exact ⟨1, 2, 16, rfl⟩
              · exact ⟨5, 13, 11, rfl⟩
              · exact ⟨3, 9, 14, rfl⟩
              · exact ⟨0, 7, 15, rfl⟩
              · exact ⟨1, 7, 15, rfl⟩
              · exact ⟨4, 17, 6, rfl⟩
              · exact ⟨0, 3, 16, rfl⟩
              · exact ⟨1, 3, 16, rfl⟩
              · exact ⟨3, 2, 16, rfl⟩
              · exact ⟨4, 9, 14, rfl⟩
              · exact ⟨2, 3, 16, rfl⟩
              · exact ⟨4, 1, 16, rfl⟩
              · exact ⟨3, 7, 15, rfl⟩
              · exact ⟨13, 7, 12, rfl⟩
            ·
              have _hlo : 516 ≤ n := by omega
              have _hhi : n ≤ 531 := by omega
              interval_cases n
              · exact ⟨0, 17, 7, rfl⟩
              · exact ⟨1, 17, 7, rfl⟩
              · exact ⟨0, 4, 16, rfl⟩
              · exact ⟨1, 4, 16, rfl⟩
              · exact ⟨0, 15, 10, rfl⟩
              · exact ⟨1, 15, 10, rfl⟩
              · exact ⟨0, 18, 5, rfl⟩
              · exact ⟨0, 10, 14, rfl⟩
              · exact ⟨1, 10, 14, rfl⟩
              · exact ⟨3, 17, 7, rfl⟩
              · exact ⟨2, 18, 5, rfl⟩
              · exact ⟨0, 8, 15, rfl⟩
              · exact ⟨1, 8, 15, rfl⟩
              · exact ⟨0, 16, 9, rfl⟩
              · exact ⟨1, 16, 9, rfl⟩
              · exact ⟨0, 5, 16, rfl⟩
          ·
            by_cases _hm_532_562 : n ≤ 547
            ·
              have _hlo : 532 ≤ n := by omega
              have _hhi : n ≤ 547 := by omega
              interval_cases n
              · exact ⟨0, 19, 0, rfl⟩
              · exact ⟨0, 19, 1, rfl⟩
              · exact ⟨1, 19, 1, rfl⟩
              · exact ⟨0, 12, 13, rfl⟩
              · exact ⟨1, 12, 13, rfl⟩
              · exact ⟨2, 19, 1, rfl⟩
              · exact ⟨0, 19, 2, rfl⟩
              · exact ⟨1, 19, 2, rfl⟩
              · exact ⟨3, 5, 16, rfl⟩
              · exact ⟨3, 19, 0, rfl⟩
              · exact ⟨2, 19, 2, rfl⟩
              · exact ⟨0, 18, 6, rfl⟩
              · exact ⟨1, 18, 6, rfl⟩
              · exact ⟨0, 17, 8, rfl⟩
              · exact ⟨1, 17, 8, rfl⟩
              · exact ⟨0, 6, 16, rfl⟩
            ·
              have _hlo : 548 ≤ n := by omega
              have _hhi : n ≤ 562 := by omega
              interval_cases n
              · exact ⟨1, 6, 16, rfl⟩
              · exact ⟨2, 17, 8, rfl⟩
              · exact ⟨7, 2, 16, rfl⟩
              · exact ⟨2, 6, 16, rfl⟩
              · exact ⟨0, 9, 15, rfl⟩
              · exact ⟨1, 9, 15, rfl⟩
              · exact ⟨0, 11, 14, rfl⟩
              · exact ⟨1, 11, 14, rfl⟩
              · exact ⟨2, 9, 15, rfl⟩
              · exact ⟨5, 19, 0, rfl⟩
              · exact ⟨2, 11, 14, rfl⟩
              · exact ⟨4, 18, 6, rfl⟩
              · exact ⟨0, 19, 4, rfl⟩
              · exact ⟨0, 0, 17, rfl⟩
              · exact ⟨0, 1, 17, rfl⟩
        ·
          by_cases _hm_563_624 : n ≤ 593
          ·
            by_cases _hm_563_593 : n ≤ 578
            ·
              have _hlo : 563 ≤ n := by omega
              have _hhi : n ≤ 578 := by omega
              interval_cases n
              · exact ⟨0, 14, 12, rfl⟩
              · exact ⟨1, 14, 12, rfl⟩
              · exact ⟨2, 0, 17, rfl⟩
              · exact ⟨0, 2, 17, rfl⟩
              · exact ⟨1, 2, 17, rfl⟩
              · exact ⟨0, 18, 7, rfl⟩
              · exact ⟨1, 18, 7, rfl⟩
              · exact ⟨2, 2, 17, rfl⟩
              · exact ⟨3, 1, 17, rfl⟩
              · exact ⟨0, 13, 13, rfl⟩
              · exact ⟨0, 3, 17, rfl⟩
              · exact ⟨1, 3, 17, rfl⟩
              · exact ⟨3, 2, 17, rfl⟩
              · exact ⟨2, 13, 13, rfl⟩
              · exact ⟨0, 19, 5, rfl⟩
              · exact ⟨0, 17, 9, rfl⟩
            ·
              have _hlo : 579 ≤ n := by omega
              have _hhi : n ≤ 593 := by omega
              interval_cases n
              · exact ⟨1, 17, 9, rfl⟩
              · exact ⟨0, 10, 15, rfl⟩
              · exact ⟨1, 10, 15, rfl⟩
              · exact ⟨2, 17, 9, rfl⟩
              · exact ⟨0, 4, 17, rfl⟩
              · exact ⟨1, 4, 17, rfl⟩
              · exact ⟨5, 19, 4, rfl⟩
              · exact ⟨3, 19, 5, rfl⟩
              · exact ⟨2, 4, 17, rfl⟩
              · exact ⟨0, 8, 16, rfl⟩
              · exact ⟨1, 8, 16, rfl⟩
              · exact ⟨0, 20, 0, rfl⟩
              · exact ⟨0, 20, 1, rfl⟩
              · exact ⟨1, 20, 1, rfl⟩
              · exact ⟨4, 19, 5, rfl⟩
          ·
            by_cases _hm_594_624 : n ≤ 609
            ·
              have _hlo : 594 ≤ n := by omega
              have _hhi : n ≤ 609 := by omega
              interval_cases n
              · exact ⟨2, 20, 0, rfl⟩
              · exact ⟨2, 20, 1, rfl⟩
              · exact ⟨0, 5, 17, rfl⟩
              · exact ⟨0, 18, 8, rfl⟩
              · exact ⟨0, 19, 6, rfl⟩
              · exact ⟨1, 19, 6, rfl⟩
              · exact ⟨2, 5, 17, rfl⟩
              · exact ⟨2, 18, 8, rfl⟩
              · exact ⟨2, 19, 6, rfl⟩
              · exact ⟨5, 17, 9, rfl⟩
              · exact ⟨4, 8, 16, rfl⟩
              · exact ⟨0, 20, 3, rfl⟩
              · exact ⟨0, 15, 12, rfl⟩
              · exact ⟨0, 16, 11, rfl⟩
              · exact ⟨1, 16, 11, rfl⟩
              · exact ⟨2, 20, 3, rfl⟩
            ·
              have _hlo : 610 ≤ n := by omega
              have _hhi : n ≤ 624 := by omega
              interval_cases n
              · exact ⟨2, 15, 12, rfl⟩
              · exact ⟨0, 11, 15, rfl⟩
              · exact ⟨0, 6, 17, rfl⟩
              · exact ⟨0, 9, 16, rfl⟩
              · exact ⟨1, 9, 16, rfl⟩
              · exact ⟨0, 17, 10, rfl⟩
              · exact ⟨1, 17, 10, rfl⟩
              · exact ⟨2, 9, 16, rfl⟩
              · exact ⟨0, 20, 4, rfl⟩
              · exact ⟨1, 20, 4, rfl⟩
              · exact ⟨3, 11, 15, rfl⟩
              · exact ⟨3, 6, 17, rfl⟩
              · exact ⟨2, 20, 4, rfl⟩
              · exact ⟨0, 19, 7, rfl⟩
              · exact ⟨1, 19, 7, rfl⟩
      ·
        by_cases _hm_625_749 : n ≤ 687
        ·
          by_cases _hm_625_687 : n ≤ 656
          ·
            by_cases _hm_625_656 : n ≤ 640
            ·
              have _hlo : 625 ≤ n := by omega
              have _hhi : n ≤ 640 := by omega
              interval_cases n
              · exact ⟨0, 13, 14, rfl⟩
              · exact ⟨1, 13, 14, rfl⟩
              · exact ⟨2, 19, 7, rfl⟩
              · exact ⟨4, 6, 17, rfl⟩
              · exact ⟨2, 13, 14, rfl⟩
              · exact ⟨0, 0, 18, rfl⟩
              · exact ⟨0, 1, 18, rfl⟩
              · exact ⟨1, 1, 18, rfl⟩
              · exact ⟨6, 18, 8, rfl⟩
              · exact ⟨2, 0, 18, rfl⟩
              · exact ⟨0, 2, 18, rfl⟩
              · exact ⟨1, 2, 18, rfl⟩
              · exact ⟨5, 6, 17, rfl⟩
              · exact ⟨5, 9, 16, rfl⟩
              · exact ⟨2, 2, 18, rfl⟩
              · exact ⟨3, 1, 18, rfl⟩
            ·
              have _hlo : 641 ≤ n := by omega
              have _hhi : n ≤ 656 := by omega
              interval_cases n
              · exact ⟨0, 10, 16, rfl⟩
              · exact ⟨0, 3, 18, rfl⟩
              · exact ⟨1, 3, 18, rfl⟩
              · exact ⟨3, 2, 18, rfl⟩
              · exact ⟨0, 12, 15, rfl⟩
              · exact ⟨1, 12, 15, rfl⟩
              · exact ⟨4, 1, 18, rfl⟩
              · exact ⟨5, 19, 7, rfl⟩
              · exact ⟨2, 12, 15, rfl⟩
              · exact ⟨3, 10, 16, rfl⟩
              · exact ⟨0, 21, 0, rfl⟩
              · exact ⟨0, 4, 18, rfl⟩
              · exact ⟨0, 8, 17, rfl⟩
              · exact ⟨1, 8, 17, rfl⟩
              · exact ⟨0, 15, 13, rfl⟩
              · exact ⟨0, 17, 11, rfl⟩
          ·
            by_cases _hm_657_687 : n ≤ 672
            ·
              have _hlo : 657 ≤ n := by omega
              have _hhi : n ≤ 672 := by omega
              interval_cases n
              · exact ⟨0, 21, 2, rfl⟩
              · exact ⟨1, 21, 2, rfl⟩
              · exact ⟨2, 15, 13, rfl⟩
              · exact ⟨2, 17, 11, rfl⟩
              · exact ⟨2, 21, 2, rfl⟩
              · exact ⟨3, 8, 17, rfl⟩
              · exact ⟨10, 14, 12, rfl⟩
              · exact ⟨3, 15, 13, rfl⟩
              · exact ⟨0, 5, 18, rfl⟩
              · exact ⟨0, 21, 3, rfl⟩
              · exact ⟨0, 18, 10, rfl⟩
              · exact ⟨1, 18, 10, rfl⟩
              · exact ⟨2, 5, 18, rfl⟩
              · exact ⟨2, 21, 3, rfl⟩
              · exact ⟨2, 18, 10, rfl⟩
              · exact ⟨0, 11, 16, rfl⟩
            ·
              have _hlo : 673 ≤ n := by omega
              have _hhi : n ≤ 687 := by omega
              interval_cases n
              · exact ⟨1, 11, 16, rfl⟩
              · exact ⟨3, 5, 18, rfl⟩
              · exact ⟨3, 21, 3, rfl⟩
              · exact ⟨2, 11, 16, rfl⟩
              · exact ⟨5, 4, 18, rfl⟩
              · exact ⟨0, 9, 17, rfl⟩
              · exact ⟨0, 21, 4, rfl⟩
              · exact ⟨1, 21, 4, rfl⟩
              · exact ⟨0, 6, 18, rfl⟩
              · exact ⟨0, 13, 15, rfl⟩
              · exact ⟨1, 13, 15, rfl⟩
              · exact ⟨7, 2, 18, rfl⟩
              · exact ⟨0, 19, 9, rfl⟩
              · exact ⟨1, 19, 9, rfl⟩
              · exact ⟨3, 9, 17, rfl⟩
        ·
          by_cases _hm_688_749 : n ≤ 718
          ·
            by_cases _hm_688_718 : n ≤ 703
            ·
              have _hlo : 688 ≤ n := by omega
              have _hhi : n ≤ 703 := by omega
              interval_cases n
              · exact ⟨3, 21, 4, rfl⟩
              · exact ⟨2, 19, 9, rfl⟩
              · exact ⟨3, 6, 18, rfl⟩
              · exact ⟨3, 13, 15, rfl⟩
              · exact ⟨5, 18, 10, rfl⟩
              · exact ⟨6, 21, 2, rfl⟩
              · exact ⟨3, 19, 9, rfl⟩
              · exact ⟨4, 21, 4, rfl⟩
              · exact ⟨0, 21, 5, rfl⟩
              · exact ⟨1, 21, 5, rfl⟩
              · exact ⟨4, 13, 15, rfl⟩
              · exact ⟨8, 2, 18, rfl⟩
              · exact ⟨0, 7, 18, rfl⟩
              · exact ⟨0, 16, 13, rfl⟩
              · exact ⟨1, 16, 13, rfl⟩
              · exact ⟨0, 0, 19, rfl⟩
            ·
              have _hlo : 704 ≤ n := by omega
              have _hhi : n ≤ 718 := by omega
              interval_cases n
              · exact ⟨0, 1, 19, rfl⟩
              · exact ⟨1, 1, 19, rfl⟩
              · exact ⟨0, 10, 17, rfl⟩
              · exact ⟨1, 10, 17, rfl⟩
              · exact ⟨0, 2, 19, rfl⟩
              · exact ⟨1, 2, 19, rfl⟩
              · exact ⟨0, 20, 8, rfl⟩
              · exact ⟨1, 20, 8, rfl⟩
              · exact ⟨2, 2, 19, rfl⟩
              · exact ⟨3, 1, 19, rfl⟩
              · exact ⟨2, 20, 8, rfl⟩
              · exact ⟨0, 3, 19, rfl⟩
              · exact ⟨0, 22, 1, rfl⟩
              · exact ⟨0, 21, 6, rfl⟩
              · exact ⟨1, 21, 6, rfl⟩
          ·
            by_cases _hm_719_749 : n ≤ 734
            ·
              have _hlo : 719 ≤ n := by omega
              have _hhi : n ≤ 734 := by omega
              interval_cases n
              · exact ⟨2, 3, 19, rfl⟩
              · exact ⟨2, 22, 1, rfl⟩
              · exact ⟨0, 22, 2, rfl⟩
              · exact ⟨0, 8, 18, rfl⟩
              · exact ⟨1, 8, 18, rfl⟩
              · exact ⟨3, 3, 19, rfl⟩
              · exact ⟨0, 4, 19, rfl⟩
              · exact ⟨1, 4, 19, rfl⟩
              · exact ⟨7, 9, 17, rfl⟩
              · exact ⟨5, 0, 19, rfl⟩
              · exact ⟨2, 4, 19, rfl⟩
              · exact ⟨0, 22, 3, rfl⟩
              · exact ⟨1, 22, 3, rfl⟩
              · exact ⟨4, 22, 1, rfl⟩
              · exact ⟨4, 21, 6, rfl⟩
              · exact ⟨2, 22, 3, rfl⟩
            ·
              have _hlo : 735 ≤ n := by omega
              have _hhi : n ≤ 749 := by omega
              interval_cases n
              · exact ⟨5, 20, 8, rfl⟩
              · exact ⟨6, 7, 18, rfl⟩
              · exact ⟨0, 11, 17, rfl⟩
              · exact ⟨0, 5, 19, rfl⟩
              · exact ⟨1, 5, 19, rfl⟩
              · exact ⟨5, 3, 19, rfl⟩
              · exact ⟨2, 11, 17, rfl⟩
              · exact ⟨0, 21, 7, rfl⟩
              · exact ⟨0, 13, 16, rfl⟩
              · exact ⟨1, 13, 16, rfl⟩
              · exact ⟨7, 21, 5, rfl⟩
              · exact ⟨2, 21, 7, rfl⟩
              · exact ⟨0, 9, 18, rfl⟩
              · exact ⟨1, 9, 18, rfl⟩
              · exact ⟨7, 7, 18, rfl⟩
    ·
      by_cases _hm_750_999 : n ≤ 874
      ·
        by_cases _hm_750_874 : n ≤ 812
        ·
          by_cases _hm_750_812 : n ≤ 781
          ·
            by_cases _hm_750_781 : n ≤ 765
            ·
              have _hlo : 750 ≤ n := by omega
              have _hhi : n ≤ 765 := by omega
              interval_cases n
              · exact ⟨0, 17, 13, rfl⟩
              · exact ⟨1, 17, 13, rfl⟩
              · exact ⟨3, 13, 16, rfl⟩
              · exact ⟨0, 18, 12, rfl⟩
              · exact ⟨0, 6, 19, rfl⟩
              · exact ⟨1, 6, 19, rfl⟩
              · exact ⟨3, 9, 18, rfl⟩
              · exact ⟨2, 18, 12, rfl⟩
              · exact ⟨2, 6, 19, rfl⟩
              · exact ⟨3, 17, 13, rfl⟩
              · exact ⟨0, 22, 5, rfl⟩
              · exact ⟨1, 22, 5, rfl⟩
              · exact ⟨3, 18, 12, rfl⟩
              · exact ⟨0, 19, 11, rfl⟩
              · exact ⟨1, 19, 11, rfl⟩
              · exact ⟨0, 15, 15, rfl⟩
            ·
              have _hlo : 766 ≤ n := by omega
              have _hhi : n ≤ 781 := by omega
              interval_cases n
              · exact ⟨1, 15, 15, rfl⟩
              · exact ⟨2, 19, 11, rfl⟩
              · exact ⟨5, 13, 16, rfl⟩
              · exact ⟨2, 15, 15, rfl⟩
              · exact ⟨4, 6, 19, rfl⟩
              · exact ⟨0, 12, 17, rfl⟩
              · exact ⟨1, 12, 17, rfl⟩
              · exact ⟨0, 7, 19, rfl⟩
              · exact ⟨1, 7, 19, rfl⟩
              · exact ⟨0, 10, 18, rfl⟩
              · exact ⟨1, 10, 18, rfl⟩
              · exact ⟨2, 7, 19, rfl⟩
              · exact ⟨5, 18, 12, rfl⟩
              · exact ⟨2, 10, 18, rfl⟩
              · exact ⟨0, 0, 20, rfl⟩
              · exact ⟨0, 1, 20, rfl⟩
          ·
            by_cases _hm_782_812 : n ≤ 797
            ·
              have _hlo : 782 ≤ n := by omega
              have _hhi : n ≤ 797 := by omega
              interval_cases n
              · exact ⟨0, 23, 0, rfl⟩
              · exact ⟨0, 14, 16, rfl⟩
              · exact ⟨1, 14, 16, rfl⟩
              · exact ⟨0, 2, 20, rfl⟩
              · exact ⟨1, 2, 20, rfl⟩
              · exact ⟨2, 14, 16, rfl⟩
              · exact ⟨0, 23, 2, rfl⟩
              · exact ⟨1, 23, 2, rfl⟩
              · exact ⟨3, 1, 20, rfl⟩
              · exact ⟨3, 23, 0, rfl⟩
              · exact ⟨0, 3, 20, rfl⟩
              · exact ⟨1, 3, 20, rfl⟩
              · exact ⟨3, 2, 20, rfl⟩
              · exact ⟨0, 8, 19, rfl⟩
              · exact ⟨1, 8, 19, rfl⟩
              · exact ⟨0, 23, 3, rfl⟩
            ·
              have _hlo : 798 ≤ n := by omega
              have _hhi : n ≤ 812 := by omega
              interval_cases n
              · exact ⟨1, 23, 3, rfl⟩
              · exact ⟨2, 8, 19, rfl⟩
              · exact ⟨5, 10, 18, rfl⟩
              · exact ⟨2, 23, 3, rfl⟩
              · exact ⟨0, 4, 20, rfl⟩
              · exact ⟨0, 17, 14, rfl⟩
              · exact ⟨0, 21, 9, rfl⟩
              · exact ⟨1, 21, 9, rfl⟩
              · exact ⟨0, 11, 18, rfl⟩
              · exact ⟨1, 11, 18, rfl⟩
              · exact ⟨0, 13, 17, rfl⟩
              · exact ⟨1, 13, 17, rfl⟩
              · exact ⟨0, 23, 4, rfl⟩
              · exact ⟨0, 16, 15, rfl⟩
              · exact ⟨1, 16, 15, rfl⟩
        ·
          by_cases _hm_813_874 : n ≤ 843
          ·
            by_cases _hm_813_843 : n ≤ 828
            ·
              have _hlo : 813 ≤ n := by omega
              have _hhi : n ≤ 828 := by omega
              interval_cases n
              · exact ⟨3, 21, 9, rfl⟩
              · exact ⟨2, 23, 4, rfl⟩
              · exact ⟨0, 5, 20, rfl⟩
              · exact ⟨1, 5, 20, rfl⟩
              · exact ⟨3, 13, 17, rfl⟩
              · exact ⟨4, 4, 20, rfl⟩
              · exact ⟨2, 5, 20, rfl⟩
              · exact ⟨0, 9, 19, rfl⟩
              · exact ⟨0, 20, 11, rfl⟩
              · exact ⟨1, 20, 11, rfl⟩
              · exact ⟨9, 21, 7, rfl⟩
              · exact ⟨2, 9, 19, rfl⟩
              · exact ⟨2, 20, 11, rfl⟩
              · exact ⟨0, 15, 16, rfl⟩
              · exact ⟨0, 23, 5, rfl⟩
              · exact ⟨1, 23, 5, rfl⟩
            ·
              have _hlo : 829 ≤ n := by omega
              have _hhi : n ≤ 843 := by omega
              interval_cases n
              · exact ⟨3, 9, 19, rfl⟩
              · exact ⟨2, 15, 16, rfl⟩
              · exact ⟨0, 6, 20, rfl⟩
              · exact ⟨1, 6, 20, rfl⟩
              · exact ⟨5, 13, 17, rfl⟩
              · exact ⟨7, 2, 20, rfl⟩
              · exact ⟨0, 22, 8, rfl⟩
              · exact ⟨1, 22, 8, rfl⟩
              · exact ⟨4, 20, 11, rfl⟩
              · exact ⟨6, 4, 20, rfl⟩
              · exact ⟨2, 22, 8, rfl⟩
              · exact ⟨0, 12, 18, rfl⟩
              · exact ⟨0, 21, 10, rfl⟩
              · exact ⟨1, 21, 10, rfl⟩
              · exact ⟨4, 23, 5, rfl⟩
          ·
            by_cases _hm_844_874 : n ≤ 859
            ·
              have _hlo : 844 ≤ n := by omega
              have _hhi : n ≤ 859 := by omega
              interval_cases n
              · exact ⟨2, 12, 18, rfl⟩
              · exact ⟨2, 21, 10, rfl⟩
              · exact ⟨5, 20, 11, rfl⟩
              · exact ⟨4, 6, 20, rfl⟩
              · exact ⟨0, 10, 19, rfl⟩
              · exact ⟨1, 10, 19, rfl⟩
              · exact ⟨0, 7, 20, rfl⟩
              · exact ⟨1, 7, 20, rfl⟩
              · exact ⟨0, 24, 0, rfl⟩
              · exact ⟨0, 24, 1, rfl⟩
              · exact ⟨1, 24, 1, rfl⟩
              · exact ⟨0, 18, 14, rfl⟩
              · exact ⟨1, 18, 14, rfl⟩
              · exact ⟨0, 19, 13, rfl⟩
              · exact ⟨0, 24, 2, rfl⟩
              · exact ⟨1, 24, 2, rfl⟩
            ·
              have _hlo : 860 ≤ n := by omega
              have _hhi : n ≤ 874 := by omega
              interval_cases n
              · exact ⟨0, 17, 15, rfl⟩
              · exact ⟨0, 0, 21, rfl⟩
              · exact ⟨0, 1, 21, rfl⟩
              · exact ⟨1, 1, 21, rfl⟩
              · exact ⟨2, 17, 15, rfl⟩
              · exact ⟨2, 0, 21, rfl⟩
              · exact ⟨0, 2, 21, rfl⟩
              · exact ⟨0, 24, 3, rfl⟩
              · exact ⟨0, 22, 9, rfl⟩
              · exact ⟨1, 22, 9, rfl⟩
              · exact ⟨2, 2, 21, rfl⟩
              · exact ⟨2, 24, 3, rfl⟩
              · exact ⟨0, 8, 20, rfl⟩
              · exact ⟨0, 3, 21, rfl⟩
              · exact ⟨1, 3, 21, rfl⟩
      ·
        by_cases _hm_875_999 : n ≤ 937
        ·
          by_cases _hm_875_937 : n ≤ 906
          ·
            by_cases _hm_875_906 : n ≤ 890
            ·
              have _hlo : 875 ≤ n := by omega
              have _hhi : n ≤ 890 := by omega
              interval_cases n
              · exact ⟨3, 2, 21, rfl⟩
              · exact ⟨2, 8, 20, rfl⟩
              · exact ⟨0, 13, 18, rfl⟩
              · exact ⟨1, 13, 18, rfl⟩
              · exact ⟨0, 11, 19, rfl⟩
              · exact ⟨0, 24, 4, rfl⟩
              · exact ⟨1, 24, 4, rfl⟩
              · exact ⟨0, 21, 11, rfl⟩
              · exact ⟨0, 4, 21, rfl⟩
              · exact ⟨1, 4, 21, rfl⟩
              · exact ⟨5, 17, 15, rfl⟩
              · exact ⟨2, 21, 11, rfl⟩
              · exact ⟨2, 4, 21, rfl⟩
              · exact ⟨3, 11, 19, rfl⟩
              · exact ⟨3, 24, 4, rfl⟩
              · exact ⟨7, 21, 10, rfl⟩
            ·
              have _hlo : 891 ≤ n := by omega
              have _hhi : n ≤ 906 := by omega
              interval_cases n
              · exact ⟨0, 15, 17, rfl⟩
              · exact ⟨1, 15, 17, rfl⟩
              · exact ⟨4, 13, 18, rfl⟩
              · exact ⟨6, 24, 2, rfl⟩
              · exact ⟨2, 15, 17, rfl⟩
              · exact ⟨0, 5, 21, rfl⟩
              · exact ⟨0, 9, 20, rfl⟩
              · exact ⟨1, 9, 20, rfl⟩
              · exact ⟨4, 4, 21, rfl⟩
              · exact ⟨2, 5, 21, rfl⟩
              · exact ⟨2, 9, 20, rfl⟩
              · exact ⟨0, 23, 8, rfl⟩
              · exact ⟨1, 23, 8, rfl⟩
              · exact ⟨5, 11, 19, rfl⟩
              · exact ⟨0, 22, 10, rfl⟩
              · exact ⟨1, 22, 10, rfl⟩
          ·
            by_cases _hm_907_937 : n ≤ 922
            ·
              have _hlo : 907 ≤ n := by omega
              have _hhi : n ≤ 922 := by omega
              interval_cases n
              · exact ⟨4, 15, 17, rfl⟩
              · exact ⟨5, 4, 21, rfl⟩
              · exact ⟨2, 22, 10, rfl⟩
              · exact ⟨0, 19, 14, rfl⟩
              · exact ⟨1, 19, 14, rfl⟩
              · exact ⟨0, 6, 21, rfl⟩
              · exact ⟨0, 12, 19, rfl⟩
              · exact ⟨1, 12, 19, rfl⟩
              · exact ⟨0, 20, 13, rfl⟩
              · exact ⟨1, 20, 13, rfl⟩
              · exact ⟨0, 14, 18, rfl⟩
              · exact ⟨0, 24, 6, rfl⟩
              · exact ⟨1, 24, 6, rfl⟩
              · exact ⟨10, 9, 19, rfl⟩
              · exact ⟨0, 17, 16, rfl⟩
              · exact ⟨1, 17, 16, rfl⟩
            ·
              have _hlo : 923 ≤ n := by omega
              have _hhi : n ≤ 937 := by omega
              interval_cases n
              · exact ⟨11, 4, 20, rfl⟩
              · exact ⟨3, 20, 13, rfl⟩
              · exact ⟨0, 10, 20, rfl⟩
              · exact ⟨0, 25, 1, rfl⟩
              · exact ⟨0, 21, 12, rfl⟩
              · exact ⟨1, 21, 12, rfl⟩
              · exact ⟨2, 10, 20, rfl⟩
              · exact ⟨2, 25, 1, rfl⟩
              · exact ⟨0, 7, 21, rfl⟩
              · exact ⟨1, 7, 21, rfl⟩
              · exact ⟨4, 14, 18, rfl⟩
              · exact ⟨3, 10, 20, rfl⟩
              · exact ⟨0, 23, 9, rfl⟩
              · exact ⟨1, 23, 9, rfl⟩
              · exact ⟨0, 16, 17, rfl⟩
        ·
          by_cases _hm_938_999 : n ≤ 968
          ·
            by_cases _hm_938_968 : n ≤ 953
            ·
              have _hlo : 938 ≤ n := by omega
              have _hhi : n ≤ 953 := by omega
              interval_cases n
              · exact ⟨1, 16, 17, rfl⟩
              · exact ⟨2, 23, 9, rfl⟩
              · exact ⟨0, 25, 3, rfl⟩
              · exact ⟨1, 25, 3, rfl⟩
              · exact ⟨4, 25, 1, rfl⟩
              · exact ⟨0, 24, 7, rfl⟩
              · exact ⟨1, 24, 7, rfl⟩
              · exact ⟨7, 5, 21, rfl⟩
              · exact ⟨0, 0, 22, rfl⟩
              · exact ⟨0, 1, 22, rfl⟩
              · exact ⟨1, 1, 22, rfl⟩
              · exact ⟨3, 25, 3, rfl⟩
              · exact ⟨0, 13, 19, rfl⟩
              · exact ⟨0, 2, 22, rfl⟩
              · exact ⟨1, 2, 22, rfl⟩
              · exact ⟨0, 8, 21, rfl⟩
            ·
              have _hlo : 954 ≤ n := by omega
              have _hhi : n ≤ 968 := by omega
              interval_cases n
              · exact ⟨1, 8, 21, rfl⟩
              · exact ⟨2, 2, 22, rfl⟩
              · exact ⟨0, 11, 20, rfl⟩
              · exact ⟨1, 11, 20, rfl⟩
              · exact ⟨0, 3, 22, rfl⟩
              · exact ⟨1, 3, 22, rfl⟩
              · exact ⟨0, 15, 18, rfl⟩
              · exact ⟨1, 15, 18, rfl⟩
              · exact ⟨2, 3, 22, rfl⟩
              · exact ⟨4, 1, 22, rfl⟩
              · exact ⟨2, 15, 18, rfl⟩
              · exact ⟨3, 11, 20, rfl⟩
              · exact ⟨4, 13, 19, rfl⟩
              · exact ⟨0, 19, 15, rfl⟩
              · exact ⟨0, 4, 22, rfl⟩
          ·
            by_cases _hm_969_999 : n ≤ 984
            ·
              have _hlo : 969 ≤ n := by omega
              have _hhi : n ≤ 984 := by omega
              interval_cases n
              · exact ⟨1, 4, 22, rfl⟩
              · exact ⟨0, 25, 5, rfl⟩
              · exact ⟨1, 25, 5, rfl⟩
              · exact ⟨0, 23, 10, rfl⟩
              · exact ⟨0, 18, 16, rfl⟩
              · exact ⟨1, 18, 16, rfl⟩
              · exact ⟨5, 13, 19, rfl⟩
              · exact ⟨0, 21, 13, rfl⟩
              · exact ⟨1, 21, 13, rfl⟩
              · exact ⟨0, 9, 21, rfl⟩
              · exact ⟨1, 9, 21, rfl⟩
              · exact ⟨2, 21, 13, rfl⟩
              · exact ⟨0, 5, 22, rfl⟩
              · exact ⟨1, 5, 22, rfl⟩
              · exact ⟨4, 19, 15, rfl⟩
              · exact ⟨4, 4, 22, rfl⟩
            ·
              have _hlo : 985 ≤ n := by omega
              have _hhi : n ≤ 999 := by omega
              interval_cases n
              · exact ⟨2, 5, 22, rfl⟩
              · exact ⟨0, 17, 17, rfl⟩
              · exact ⟨1, 17, 17, rfl⟩
              · exact ⟨4, 23, 10, rfl⟩
              · exact ⟨4, 18, 16, rfl⟩
              · exact ⟨0, 12, 20, rfl⟩
              · exact ⟨0, 22, 12, rfl⟩
              · exact ⟨1, 22, 12, rfl⟩
              · exact ⟨5, 4, 22, rfl⟩
              · exact ⟨2, 12, 20, rfl⟩
              · exact ⟨2, 22, 12, rfl⟩
              · exact ⟨6, 15, 18, rfl⟩
              · exact ⟨0, 6, 22, rfl⟩
              · exact ⟨1, 6, 22, rfl⟩
              · exact ⟨3, 12, 20, rfl⟩
