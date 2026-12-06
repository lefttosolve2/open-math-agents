import OMAReductions.R_oeis_a398132_R1
import Mathlib.Tactic

theorem OMA.solution : OMA.R_oeis_a398132_R1.H1 := by
  intro n hhi hn hlo
  by_cases _hm_4_400 : n ≤ 202
  ·
    by_cases _hm_4_202 : n ≤ 103
    ·
      by_cases _hm_4_103 : n ≤ 53
      ·
        by_cases _hm_4_53 : n ≤ 28
        ·
          by_cases _hm_4_28 : n ≤ 16
          ·
            have _hlo : 4 ≤ n := by omega
            have _hhi : n ≤ 16 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exact ⟨3, 7, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨3, 11, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨5, 17, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨7, 19, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
          ·
            have _hlo : 17 ≤ n := by omega
            have _hhi : n ≤ 28 := by omega
            interval_cases n
            · exact ⟨11, 23, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨7, 31, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨17, 29, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
        ·
          by_cases _hm_29_53 : n ≤ 41
          ·
            have _hlo : 29 ≤ n := by omega
            have _hhi : n ≤ 41 := by omega
            interval_cases n
            · exact ⟨17, 41, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨19, 43, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨31, 43, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨29, 53, by norm_num, by norm_num, by omega, by omega, rfl⟩
          ·
            have _hlo : 42 ≤ n := by omega
            have _hhi : n ≤ 53 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exact ⟨19, 67, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨41, 53, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨47, 59, by norm_num, by norm_num, by omega, by omega, rfl⟩
      ·
        by_cases _hm_54_103 : n ≤ 78
        ·
          by_cases _hm_54_78 : n ≤ 66
          ·
            have _hlo : 54 ≤ n := by omega
            have _hhi : n ≤ 66 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨47, 71, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨43, 79, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
          ·
            have _hlo : 67 ≤ n := by omega
            have _hhi : n ≤ 78 := by omega
            interval_cases n
            · exact ⟨61, 73, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨59, 83, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨67, 79, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
        ·
          by_cases _hm_79_103 : n ≤ 91
          ·
            have _hlo : 79 ≤ n := by omega
            have _hhi : n ≤ 91 := by omega
            interval_cases n
            · exact ⟨61, 97, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨59, 107, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨71, 107, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
          ·
            have _hlo : 92 ≤ n := by omega
            have _hhi : n ≤ 103 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨67, 127, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨89, 113, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨97, 109, by norm_num, by norm_num, by omega, by omega, rfl⟩
    ·
      by_cases _hm_104_202 : n ≤ 153
      ·
        by_cases _hm_104_153 : n ≤ 128
        ·
          by_cases _hm_104_128 : n ≤ 116
          ·
            have _hlo : 104 ≤ n := by omega
            have _hhi : n ≤ 116 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨101, 113, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨79, 139, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨89, 137, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
          ·
            have _hlo : 117 ≤ n := by omega
            have _hhi : n ≤ 128 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨103, 151, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
        ·
          by_cases _hm_129_153 : n ≤ 141
          ·
            have _hlo : 129 ≤ n := by omega
            have _hhi : n ≤ 141 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨113, 149, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨107, 167, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨127, 151, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
          ·
            have _hlo : 142 ≤ n := by omega
            have _hhi : n ≤ 153 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨131, 167, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨139, 163, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
      ·
        by_cases _hm_154_202 : n ≤ 178
        ·
          by_cases _hm_154_178 : n ≤ 166
          ·
            have _hlo : 154 ≤ n := by omega
            have _hhi : n ≤ 166 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨151, 163, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨127, 199, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
          ·
            have _hlo : 167 ≤ n := by omega
            have _hhi : n ≤ 178 := by omega
            interval_cases n
            · exact ⟨137, 197, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨167, 179, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
        ·
          by_cases _hm_179_202 : n ≤ 190
          ·
            have _hlo : 179 ≤ n := by omega
            have _hhi : n ≤ 190 := by omega
            interval_cases n
            · exact ⟨167, 191, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨163, 199, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
          ·
            have _hlo : 191 ≤ n := by omega
            have _hhi : n ≤ 202 := by omega
            interval_cases n
            · exact ⟨149, 233, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨163, 223, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨167, 227, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨157, 241, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
  ·
    by_cases _hm_203_400 : n ≤ 301
    ·
      by_cases _hm_203_301 : n ≤ 252
      ·
        by_cases _hm_203_252 : n ≤ 227
        ·
          by_cases _hm_203_227 : n ≤ 215
          ·
            have _hlo : 203 ≤ n := by omega
            have _hhi : n ≤ 215 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨199, 223, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
          ·
            have _hlo : 216 ≤ n := by omega
            have _hhi : n ≤ 227 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨163, 283, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨197, 257, by norm_num, by norm_num, by omega, by omega, rfl⟩
        ·
          by_cases _hm_228_252 : n ≤ 240
          ·
            have _hlo : 228 ≤ n := by omega
            have _hhi : n ≤ 240 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exact ⟨181, 277, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨227, 239, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨227, 251, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
          ·
            have _hlo : 241 ≤ n := by omega
            have _hhi : n ≤ 252 := by omega
            interval_cases n
            · exact ⟨211, 271, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨239, 263, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
      ·
        by_cases _hm_253_301 : n ≤ 277
        ·
          by_cases _hm_253_277 : n ≤ 265
          ·
            have _hlo : 253 ≤ n := by omega
            have _hhi : n ≤ 265 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨251, 263, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨257, 269, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
          ·
            have _hlo : 266 ≤ n := by omega
            have _hhi : n ≤ 277 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨257, 281, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨229, 313, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨271, 283, by norm_num, by norm_num, by omega, by omega, rfl⟩
        ·
          by_cases _hm_278_301 : n ≤ 289
          ·
            have _hlo : 278 ≤ n := by omega
            have _hhi : n ≤ 289 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨269, 293, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨229, 337, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
          ·
            have _hlo : 290 ≤ n := by omega
            have _hhi : n ≤ 301 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨269, 317, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
    ·
      by_cases _hm_302_400 : n ≤ 351
      ·
        by_cases _hm_302_351 : n ≤ 326
        ·
          by_cases _hm_302_326 : n ≤ 314
          ·
            have _hlo : 302 ≤ n := by omega
            have _hhi : n ≤ 314 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨283, 331, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨269, 353, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨277, 349, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
          ·
            have _hlo : 315 ≤ n := by omega
            have _hhi : n ≤ 326 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨281, 353, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
        ·
          by_cases _hm_327_351 : n ≤ 339
          ·
            have _hlo : 327 ≤ n := by omega
            have _hhi : n ≤ 339 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨313, 349, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨307, 367, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
          ·
            have _hlo : 340 ≤ n := by omega
            have _hhi : n ≤ 351 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨311, 383, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exact ⟨331, 367, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
      ·
        by_cases _hm_352_400 : n ≤ 376
        ·
          by_cases _hm_352_376 : n ≤ 364
          ·
            have _hlo : 352 ≤ n := by omega
            have _hhi : n ≤ 364 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exact ⟨347, 359, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨317, 401, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
          ·
            have _hlo : 365 ≤ n := by omega
            have _hhi : n ≤ 376 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨337, 397, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨367, 379, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
        ·
          by_cases _hm_377_400 : n ≤ 388
          ·
            have _hlo : 377 ≤ n := by omega
            have _hhi : n ≤ 388 := by omega
            interval_cases n
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨349, 409, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨347, 419, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
          ·
            have _hlo : 389 ≤ n := by omega
            have _hhi : n ≤ 400 := by omega
            interval_cases n
            · exact ⟨359, 419, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exact ⟨373, 421, by norm_num, by norm_num, by omega, by omega, rfl⟩
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
            · exfalso; revert hn; norm_num
