import OMAReductions.R_oeis_a247867_R1

theorem OMA.solution : OMA.R_oeis_a247867_R1.H1 := by
  intro k hhi hk hk2 hlo
  by_cases _hm_5_1000 : k ≤ 502
  ·
    by_cases _hm_5_502 : k ≤ 253
    ·
      by_cases _hm_5_253 : k ≤ 129
      ·
        by_cases _hm_5_129 : k ≤ 67
        ·
          by_cases _hm_5_67 : k ≤ 36
          ·
            by_cases _hm_5_36 : k ≤ 20
            ·
              have _hlo : 5 ≤ k := by omega
              have _hhi : k ≤ 20 := by omega
              interval_cases k
              · exact ⟨13, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨71, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 21 ≤ k := by omega
              have _hhi : k ≤ 36 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨157, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
          ·
            by_cases _hm_37_67 : k ≤ 52
            ·
              have _hlo : 37 ≤ k := by omega
              have _hhi : k ≤ 52 := by omega
              interval_cases k
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨263, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 53 ≤ k := by omega
              have _hhi : k ≤ 67 := by omega
              interval_cases k
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨457, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
        ·
          by_cases _hm_68_129 : k ≤ 98
          ·
            by_cases _hm_68_98 : k ≤ 83
            ·
              have _hlo : 68 ≤ k := by omega
              have _hhi : k ≤ 83 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨599, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
            ·
              have _hlo : 84 ≤ k := by omega
              have _hhi : k ≤ 98 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
          ·
            by_cases _hm_99_129 : k ≤ 114
            ·
              have _hlo : 99 ≤ k := by omega
              have _hhi : k ≤ 114 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨1019, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨1109, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 115 ≤ k := by omega
              have _hhi : k ≤ 129 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
      ·
        by_cases _hm_130_253 : k ≤ 191
        ·
          by_cases _hm_130_191 : k ≤ 160
          ·
            by_cases _hm_130_160 : k ≤ 145
            ·
              have _hlo : 130 ≤ k := by omega
              have _hhi : k ≤ 145 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨1607, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 146 ≤ k := by omega
              have _hhi : k ≤ 160 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨1823, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
          ·
            by_cases _hm_161_191 : k ≤ 176
            ·
              have _hlo : 161 ≤ k := by omega
              have _hhi : k ≤ 176 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 177 ≤ k := by omega
              have _hhi : k ≤ 191 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨2399, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨2647, by norm_num, by norm_num, by norm_num⟩
        ·
          by_cases _hm_192_253 : k ≤ 222
          ·
            by_cases _hm_192_222 : k ≤ 207
            ·
              have _hlo : 192 ≤ k := by omega
              have _hhi : k ≤ 207 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨2767, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 208 ≤ k := by omega
              have _hhi : k ≤ 222 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
          ·
            by_cases _hm_223_253 : k ≤ 238
            ·
              have _hlo : 223 ≤ k := by omega
              have _hhi : k ≤ 238 := by omega
              interval_cases k
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨3433, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 239 ≤ k := by omega
              have _hhi : k ≤ 253 := by omega
              interval_cases k
              · exact ⟨3697, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
    ·
      by_cases _hm_254_502 : k ≤ 378
      ·
        by_cases _hm_254_378 : k ≤ 316
        ·
          by_cases _hm_254_316 : k ≤ 285
          ·
            by_cases _hm_254_285 : k ≤ 269
            ·
              have _hlo : 254 ≤ k := by omega
              have _hhi : k ≤ 269 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨4421, by norm_num, by norm_num, by norm_num⟩
            ·
              have _hlo : 270 ≤ k := by omega
              have _hhi : k ≤ 285 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨4721, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
          ·
            by_cases _hm_286_316 : k ≤ 301
            ·
              have _hlo : 286 ≤ k := by omega
              have _hhi : k ≤ 301 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 302 ≤ k := by omega
              have _hhi : k ≤ 316 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨5501, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
        ·
          by_cases _hm_317_378 : k ≤ 347
          ·
            by_cases _hm_317_347 : k ≤ 332
            ·
              have _hlo : 317 ≤ k := by omega
              have _hhi : k ≤ 332 := by omega
              interval_cases k
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 333 ≤ k := by omega
              have _hhi : k ≤ 347 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨6469, by norm_num, by norm_num, by norm_num⟩
          ·
            by_cases _hm_348_378 : k ≤ 363
            ·
              have _hlo : 348 ≤ k := by omega
              have _hhi : k ≤ 363 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 364 ≤ k := by omega
              have _hhi : k ≤ 378 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
      ·
        by_cases _hm_379_502 : k ≤ 440
        ·
          by_cases _hm_379_440 : k ≤ 409
          ·
            by_cases _hm_379_409 : k ≤ 394
            ·
              have _hlo : 379 ≤ k := by omega
              have _hhi : k ≤ 394 := by omega
              interval_cases k
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 395 ≤ k := by omega
              have _hhi : k ≤ 409 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
          ·
            by_cases _hm_410_440 : k ≤ 425
            ·
              have _hlo : 410 ≤ k := by omega
              have _hhi : k ≤ 425 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨8581, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 426 ≤ k := by omega
              have _hhi : k ≤ 440 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨8951, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
        ·
          by_cases _hm_441_502 : k ≤ 471
          ·
            by_cases _hm_441_471 : k ≤ 456
            ·
              have _hlo : 441 ≤ k := by omega
              have _hhi : k ≤ 456 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 457 ≤ k := by omega
              have _hhi : k ≤ 471 := by omega
              interval_cases k
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨9901, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
          ·
            by_cases _hm_472_502 : k ≤ 487
            ·
              have _hlo : 472 ≤ k := by omega
              have _hhi : k ≤ 487 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
            ·
              have _hlo : 488 ≤ k := by omega
              have _hhi : k ≤ 502 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
  ·
    by_cases _hm_503_1000 : k ≤ 751
    ·
      by_cases _hm_503_751 : k ≤ 627
      ·
        by_cases _hm_503_627 : k ≤ 565
        ·
          by_cases _hm_503_565 : k ≤ 534
          ·
            by_cases _hm_503_534 : k ≤ 518
            ·
              have _hlo : 503 ≤ k := by omega
              have _hhi : k ≤ 518 := by omega
              interval_cases k
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 519 ≤ k := by omega
              have _hhi : k ≤ 534 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨11897, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
          ·
            by_cases _hm_535_565 : k ≤ 550
            ·
              have _hlo : 535 ≤ k := by omega
              have _hhi : k ≤ 550 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 551 ≤ k := by omega
              have _hhi : k ≤ 565 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
        ·
          by_cases _hm_566_627 : k ≤ 596
          ·
            by_cases _hm_566_596 : k ≤ 581
            ·
              have _hlo : 566 ≤ k := by omega
              have _hhi : k ≤ 581 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨13577, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 582 ≤ k := by omega
              have _hhi : k ≤ 596 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
          ·
            by_cases _hm_597_627 : k ≤ 612
            ·
              have _hlo : 597 ≤ k := by omega
              have _hhi : k ≤ 612 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨14669, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 613 ≤ k := by omega
              have _hhi : k ≤ 627 := by omega
              interval_cases k
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨15329, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
      ·
        by_cases _hm_628_751 : k ≤ 689
        ·
          by_cases _hm_628_689 : k ≤ 658
          ·
            by_cases _hm_628_658 : k ≤ 643
            ·
              have _hlo : 628 ≤ k := by omega
              have _hhi : k ≤ 643 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨16229, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
            ·
              have _hlo : 644 ≤ k := by omega
              have _hhi : k ≤ 658 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
          ·
            by_cases _hm_659_689 : k ≤ 674
            ·
              have _hlo : 659 ≤ k := by omega
              have _hhi : k ≤ 674 := by omega
              interval_cases k
              · exact ⟨16921, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 675 ≤ k := by omega
              have _hhi : k ≤ 689 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
        ·
          by_cases _hm_690_751 : k ≤ 720
          ·
            by_cases _hm_690_720 : k ≤ 705
            ·
              have _hlo : 690 ≤ k := by omega
              have _hhi : k ≤ 705 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 706 ≤ k := by omega
              have _hhi : k ≤ 720 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
          ·
            by_cases _hm_721_751 : k ≤ 736
            ·
              have _hlo : 721 ≤ k := by omega
              have _hhi : k ≤ 736 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 737 ≤ k := by omega
              have _hhi : k ≤ 751 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
    ·
      by_cases _hm_752_1000 : k ≤ 876
      ·
        by_cases _hm_752_876 : k ≤ 814
        ·
          by_cases _hm_752_814 : k ≤ 783
          ·
            by_cases _hm_752_783 : k ≤ 767
            ·
              have _hlo : 752 ≤ k := by omega
              have _hhi : k ≤ 767 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 768 ≤ k := by omega
              have _hhi : k ≤ 783 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
          ·
            by_cases _hm_784_814 : k ≤ 799
            ·
              have _hlo : 784 ≤ k := by omega
              have _hhi : k ≤ 799 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 800 ≤ k := by omega
              have _hhi : k ≤ 814 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨23011, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
        ·
          by_cases _hm_815_876 : k ≤ 845
          ·
            by_cases _hm_815_845 : k ≤ 830
            ·
              have _hlo : 815 ≤ k := by omega
              have _hhi : k ≤ 830 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨23531, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨23789, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 831 ≤ k := by omega
              have _hhi : k ≤ 845 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
          ·
            by_cases _hm_846_876 : k ≤ 861
            ·
              have _hlo : 846 ≤ k := by omega
              have _hhi : k ≤ 861 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨25097, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 862 ≤ k := by omega
              have _hhi : k ≤ 876 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
      ·
        by_cases _hm_877_1000 : k ≤ 938
        ·
          by_cases _hm_877_938 : k ≤ 907
          ·
            by_cases _hm_877_907 : k ≤ 892
            ·
              have _hlo : 877 ≤ k := by omega
              have _hhi : k ≤ 892 := by omega
              interval_cases k
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exact ⟨26153, by norm_num, by norm_num, by norm_num⟩
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 893 ≤ k := by omega
              have _hhi : k ≤ 907 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
          ·
            by_cases _hm_908_938 : k ≤ 923
            ·
              have _hlo : 908 ≤ k := by omega
              have _hhi : k ≤ 923 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 924 ≤ k := by omega
              have _hhi : k ≤ 938 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
        ·
          by_cases _hm_939_1000 : k ≤ 969
          ·
            by_cases _hm_939_969 : k ≤ 954
            ·
              have _hlo : 939 ≤ k := by omega
              have _hhi : k ≤ 954 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 955 ≤ k := by omega
              have _hhi : k ≤ 969 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
          ·
            by_cases _hm_970_1000 : k ≤ 985
            ·
              have _hlo : 970 ≤ k := by omega
              have _hhi : k ≤ 985 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
            ·
              have _hlo : 986 ≤ k := by omega
              have _hhi : k ≤ 1000 := by omega
              interval_cases k
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk2; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
              · exfalso; revert hk; norm_num
