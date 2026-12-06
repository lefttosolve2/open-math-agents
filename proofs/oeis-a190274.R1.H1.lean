import OMAReductions.R_oeis_a190274_R1

theorem OMA.solution : OMA.R_oeis_a190274_R1.H1 := by
  intro p hhi hp hlo
  by_cases _hm_3_400 : p ≤ 201
  ·
    by_cases _hm_3_201 : p ≤ 102
    ·
      by_cases _hm_3_102 : p ≤ 52
      ·
        by_cases _hm_3_52 : p ≤ 27
        ·
          by_cases _hm_3_27 : p ≤ 15
          ·
            have _hlo : 3 ≤ p := by omega
            have _hhi : p ≤ 15 := by omega
            interval_cases p
            · exact ⟨2, 3, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨2, 7, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨2, 11, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 19, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨2, 23, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
          ·
            have _hlo : 16 ≤ p := by omega
            have _hhi : p ≤ 27 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exact ⟨2, 31, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨3, 53, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 43, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
        ·
          by_cases _hm_28_52 : p ≤ 40
          ·
            have _hlo : 28 ≤ p := by omega
            have _hhi : p ≤ 40 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exact ⟨3, 83, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨2, 59, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 71, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
          ·
            have _hlo : 41 ≤ p := by omega
            have _hhi : p ≤ 52 := by omega
            interval_cases p
            · exact ⟨2, 79, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨2, 83, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨3, 137, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
      ·
        by_cases _hm_53_102 : p ≤ 77
        ·
          by_cases _hm_53_77 : p ≤ 65
          ·
            have _hlo : 53 ≤ p := by omega
            have _hhi : p ≤ 65 := by omega
            interval_cases p
            · exact ⟨2, 103, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨3, 173, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨3, 179, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
          ·
            have _hlo : 66 ≤ p := by omega
            have _hhi : p ≤ 77 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exact ⟨2, 131, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 139, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨5, 359, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
        ·
          by_cases _hm_78_102 : p ≤ 90
          ·
            have _hlo : 78 ≤ p := by omega
            have _hhi : p ≤ 90 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exact ⟨3, 233, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 163, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨3, 263, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
          ·
            have _hlo : 91 ≤ p := by omega
            have _hhi : p ≤ 102 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 191, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 199, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
    ·
      by_cases _hm_103_201 : p ≤ 152
      ·
        by_cases _hm_103_152 : p ≤ 127
        ·
          by_cases _hm_103_127 : p ≤ 115
          ·
            have _hlo : 103 ≤ p := by omega
            have _hhi : p ≤ 115 := by omega
            interval_cases p
            · exact ⟨5, 509, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 211, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨11, 1187, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 223, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
          ·
            have _hlo : 116 ≤ p := by omega
            have _hhi : p ≤ 127 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 251, by norm_num, by norm_num, by omega, rfl⟩
        ·
          by_cases _hm_128_152 : p ≤ 140
          ·
            have _hlo : 128 ≤ p := by omega
            have _hhi : p ≤ 140 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨3, 389, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 271, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨19, 2621, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
          ·
            have _hlo : 141 ≤ p := by omega
            have _hhi : p ≤ 152 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨3, 443, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨3, 449, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
      ·
        by_cases _hm_153_201 : p ≤ 177
        ·
          by_cases _hm_153_177 : p ≤ 165
          ·
            have _hlo : 153 ≤ p := by omega
            have _hhi : p ≤ 165 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 311, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨5, 809, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
          ·
            have _hlo : 166 ≤ p := by omega
            have _hhi : p ≤ 177 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exact ⟨2, 331, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨5, 859, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
        ·
          by_cases _hm_178_201 : p ≤ 189
          ·
            have _hlo : 178 ≤ p := by omega
            have _hhi : p ≤ 189 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exact ⟨23, 4093, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨2, 359, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
          ·
            have _hlo : 190 ≤ p := by omega
            have _hhi : p ≤ 201 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exact ⟨2, 379, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨2, 383, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨3, 587, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨3, 593, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
  ·
    by_cases _hm_202_400 : p ≤ 301
    ·
      by_cases _hm_202_301 : p ≤ 251
      ·
        by_cases _hm_202_251 : p ≤ 226
        ·
          by_cases _hm_202_226 : p ≤ 214
          ·
            have _hlo : 202 ≤ p := by omega
            have _hhi : p ≤ 214 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 419, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
          ·
            have _hlo : 215 ≤ p := by omega
            have _hhi : p ≤ 226 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 443, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
        ·
          by_cases _hm_227_251 : p ≤ 239
          ·
            have _hlo : 227 ≤ p := by omega
            have _hhi : p ≤ 239 := by omega
            interval_cases p
            · exact ⟨3, 677, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨3, 683, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 463, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨11, 2617, by norm_num, by norm_num, by omega, rfl⟩
          ·
            have _hlo : 240 ≤ p := by omega
            have _hhi : p ≤ 251 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exact ⟨2, 479, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 499, by norm_num, by norm_num, by omega, rfl⟩
      ·
        by_cases _hm_252_301 : p ≤ 276
        ·
          by_cases _hm_252_276 : p ≤ 264
          ·
            have _hlo : 252 ≤ p := by omega
            have _hhi : p ≤ 264 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨5, 1279, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 523, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
          ·
            have _hlo : 265 ≤ p := by omega
            have _hhi : p ≤ 276 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨23, 6163, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨3, 809, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
        ·
          by_cases _hm_277_301 : p ≤ 289
          ·
            have _hlo : 277 ≤ p := by omega
            have _hhi : p ≤ 289 := by omega
            interval_cases p
            · exact ⟨3, 827, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨3, 839, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨2, 563, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
          ·
            have _hlo : 290 ≤ p := by omega
            have _hhi : p ≤ 301 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨5, 1459, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
    ·
      by_cases _hm_302_400 : p ≤ 351
      ·
        by_cases _hm_302_351 : p ≤ 326
        ·
          by_cases _hm_302_326 : p ≤ 314
          ·
            have _hlo : 302 ≤ p := by omega
            have _hhi : p ≤ 314 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨7, 2141, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 619, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨5, 1559, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
          ·
            have _hlo : 315 ≤ p := by omega
            have _hhi : p ≤ 326 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 631, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
        ·
          by_cases _hm_327_351 : p ≤ 339
          ·
            have _hlo : 327 ≤ p := by omega
            have _hhi : p ≤ 339 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 659, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨7, 2351, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
          ·
            have _hlo : 340 ≤ p := by omega
            have _hhi : p ≤ 351 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 691, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exact ⟨13, 4523, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
      ·
        by_cases _hm_352_400 : p ≤ 376
        ·
          by_cases _hm_352_376 : p ≤ 364
          ·
            have _hlo : 352 ≤ p := by omega
            have _hhi : p ≤ 364 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exact ⟨5, 1759, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨5, 1789, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
          ·
            have _hlo : 365 ≤ p := by omega
            have _hhi : p ≤ 376 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨3, 1097, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨2, 743, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
        ·
          by_cases _hm_377_400 : p ≤ 388
          ·
            have _hlo : 377 ≤ p := by omega
            have _hhi : p ≤ 388 := by omega
            interval_cases p
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨5, 1889, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨11, 4201, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
          ·
            have _hlo : 389 ≤ p := by omega
            have _hhi : p ≤ 400 := by omega
            interval_cases p
            · exact ⟨3, 1163, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exact ⟨3, 1187, by norm_num, by norm_num, by omega, rfl⟩
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
            · exfalso; revert hp; norm_num
