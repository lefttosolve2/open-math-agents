import OMAReductions.R_oeis_a276717_R1

theorem OMA.solution : OMA.R_oeis_a276717_R1.H1 := by
  intro n hhi hlo _
  by_cases _hm_3_300 : n ≤ 151
  ·
    by_cases _hm_3_151 : n ≤ 77
    ·
      by_cases _hm_3_77 : n ≤ 40
      ·
        by_cases _hm_3_40 : n ≤ 21
        ·
          have _hlo : 3 ≤ n := by omega
          have _hhi : n ≤ 21 := by omega
          interval_cases n
          · exact ⟨5, 2, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨7, 3, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨17, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨11, 5, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨13, 6, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨37, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨17, 8, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨19, 9, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨113, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨23, 11, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨137, 2, 5, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨71, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨29, 14, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨31, 15, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨281, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨199, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨37, 18, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨373, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨41, 20, 2, by norm_num, by decide, by decide, by decide⟩
        ·
          have _hlo : 22 ≤ n := by omega
          have _hhi : n ≤ 40 := by omega
          interval_cases n
          · exact ⟨43, 21, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨521, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨47, 23, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨617, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨433, 3, 5, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨53, 26, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨757, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨809, 2, 5, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨59, 29, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨61, 30, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨997, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨577, 8, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨67, 33, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨1217, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨71, 35, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨73, 36, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨1319, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨1009, 8, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨79, 39, 2, by norm_num, by decide, by decide, by decide⟩
      ·
        by_cases _hm_41_77 : n ≤ 59
        ·
          have _hlo : 41 ≤ n := by omega
          have _hhi : n ≤ 59 := by omega
          interval_cases n
          · exact ⟨1553, 2, 7, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨83, 41, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨1721, 2, 7, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨1811, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨89, 44, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨2089, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨1993, 6, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨2179, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨97, 48, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨2473, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨101, 50, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨103, 51, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨2801, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨107, 53, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨109, 54, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨3109, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨113, 56, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨3121, 3, 5, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨2969, 8, 3, by norm_num, by decide, by decide, by decide⟩
        ·
          have _hlo : 60 ≤ n := by omega
          have _hhi : n ≤ 77 := by omega
          interval_cases n
          · exact ⟨3257, 7, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨3209, 8, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨3719, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨3457, 8, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨127, 63, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨4217, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨131, 65, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨4481, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨4597, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨137, 68, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨139, 69, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨3313, 12, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨5059, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨5113, 6, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨5449, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨149, 74, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨151, 75, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨5417, 8, 3, by norm_num, by decide, by decide, by decide⟩
    ·
      by_cases _hm_78_151 : n ≤ 114
      ·
        by_cases _hm_78_114 : n ≤ 96
        ·
          have _hlo : 78 ≤ n := by omega
          have _hhi : n ≤ 96 := by omega
          interval_cases n
          · exact ⟨5741, 7, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨157, 78, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨6373, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨6553, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨163, 81, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨6673, 6, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨167, 83, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨4481, 14, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨7369, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨173, 86, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨7717, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨2089, 18, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨179, 89, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨181, 90, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨8221, 3, 5, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨8641, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨3923, 17, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨8513, 8, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨191, 95, 2, by norm_num, by decide, by decide, by decide⟩
        ·
          have _hlo : 97 ≤ n := by omega
          have _hhi : n ≤ 114 := by omega
          interval_cases n
          · exact ⟨193, 96, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨9479, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨197, 98, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨199, 99, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨10193, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨10061, 7, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨10601, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨10789, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨10513, 8, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨211, 105, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨10937, 8, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨11321, 7, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨11369, 8, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨12073, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨11321, 10, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨223, 111, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨12553, 6, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨227, 113, 2, by norm_num, by decide, by decide, by decide⟩
      ·
        by_cases _hm_115_151 : n ≤ 133
        ·
          have _hlo : 115 ≤ n := by omega
          have _hhi : n ≤ 133 := by omega
          interval_cases n
          · exact ⟨229, 114, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨13331, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨233, 116, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨13799, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨14153, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨239, 119, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨241, 120, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨14759, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨15121, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨15349, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨1801, 24, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨251, 125, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨15913, 6, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨15053, 11, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨257, 128, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨15569, 11, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨16649, 8, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨263, 131, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨17681, 2, 3, by norm_num, by decide, by decide, by decide⟩
        ·
          have _hlo : 134 ≤ n := by omega
          have _hhi : n ≤ 151 := by omega
          interval_cases n
          · exact ⟨17929, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨269, 134, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨271, 135, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨18553, 6, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨18919, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨277, 138, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨18269, 11, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨281, 140, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨283, 141, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨20441, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨20611, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨21017, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨21191, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨293, 146, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨2221, 27, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨22193, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨22157, 7, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨22769, 2, 5, by norm_num, by decide, by decide, by decide⟩
  ·
    by_cases _hm_152_300 : n ≤ 226
    ·
      by_cases _hm_152_226 : n ≤ 189
      ·
        by_cases _hm_152_189 : n ≤ 170
        ·
          have _hlo : 152 ≤ n := by omega
          have _hhi : n ≤ 170 := by omega
          interval_cases n
          · exact ⟨21773, 11, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨22409, 10, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨307, 153, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨6449, 26, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨311, 155, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨313, 156, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨23633, 11, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨317, 158, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨16339, 21, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨25913, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨26119, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨26561, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨7213, 27, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨26713, 8, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨331, 165, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨27673, 6, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨28099, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨337, 168, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨28657, 3, 5, by norm_num, by decide, by decide, by decide⟩
        ·
          have _hlo : 171 ≤ n := by omega
          have _hhi : n ≤ 189 := by omega
          interval_cases n
          · exact ⟨28729, 8, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨26209, 15, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨29921, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨347, 173, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨349, 174, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨30949, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨353, 176, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨31657, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨30313, 12, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨359, 179, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨31033, 12, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨32999, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨15913, 26, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨367, 183, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨34217, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨34471, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨373, 186, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨35317, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨34721, 10, 3, by norm_num, by decide, by decide, by decide⟩
      ·
        by_cases _hm_190_226 : n ≤ 208
        ·
          have _hlo : 190 ≤ n := by omega
          have _hhi : n ≤ 208 := by omega
          interval_cases n
          · exact ⟨379, 189, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨36473, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨383, 191, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨35521, 12, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨37511, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨389, 194, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨33503, 17, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨38593, 6, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨39079, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨397, 198, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨38669, 11, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨401, 200, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨31543, 21, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨41201, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨41491, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨409, 204, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨42409, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨42841, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨43237, 3, 3, by norm_num, by decide, by decide, by decide⟩
        ·
          have _hlo : 209 ≤ n := by omega
          have _hhi : n ≤ 226 := by omega
          interval_cases n
          · exact ⟨41953, 12, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨419, 209, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨421, 210, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨44917, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨45361, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨40883, 17, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨44497, 12, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨431, 215, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨433, 216, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨47497, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨37313, 22, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨439, 219, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨40841, 20, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨443, 221, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨41729, 20, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨50051, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨449, 224, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨50951, 5, 3, by norm_num, by decide, by decide, by decide⟩
    ·
      by_cases _hm_227_300 : n ≤ 263
      ·
        by_cases _hm_227_263 : n ≤ 245
        ·
          have _hlo : 227 ≤ n := by omega
          have _hhi : n ≤ 245 := by omega
          interval_cases n
          · exact ⟨51521, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨51859, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨457, 228, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨16963, 33, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨461, 230, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨463, 231, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨53777, 8, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨467, 233, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨55217, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨52321, 15, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨38593, 26, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨56519, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨54377, 14, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨479, 239, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨58073, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨58537, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨58537, 8, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨487, 243, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨60017, 2, 3, by norm_num, by decide, by decide, by decide⟩
        ·
          have _hlo : 246 ≤ n := by omega
          have _hhi : n ≤ 263 := by omega
          interval_cases n
          · exact ⟨491, 245, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨61001, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨61379, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨61001, 10, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨499, 249, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨60257, 14, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨503, 251, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨63793, 6, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨64489, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨509, 254, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨60623, 17, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨66041, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨66221, 7, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨67073, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨62687, 17, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨521, 260, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨523, 261, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨63337, 18, 3, by norm_num, by decide, by decide, by decide⟩
      ·
        by_cases _hm_264_300 : n ≤ 282
        ·
          have _hlo : 264 ≤ n := by omega
          have _hhi : n ≤ 282 := by omega
          interval_cases n
          · exact ⟨67499, 13, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨70009, 6, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨70729, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨70289, 10, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨71699, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨72353, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨71569, 11, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨541, 270, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨73859, 5, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨74521, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨547, 273, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨75617, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨75833, 7, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨68729, 20, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨68023, 21, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨557, 278, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨77069, 11, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨78929, 2, 5, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨563, 281, 2, by norm_num, by decide, by decide, by decide⟩
        ·
          have _hlo : 283 ≤ n := by omega
          have _hhi : n ≤ 300 := by omega
          interval_cases n
          · exact ⟨79873, 6, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨80629, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨569, 284, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨571, 285, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨82361, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨82601, 7, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨577, 288, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨79187, 17, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨84673, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨85237, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨84121, 12, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨587, 293, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨85297, 12, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨87589, 3, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨593, 296, 2, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨87473, 11, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨89393, 2, 3, by norm_num, by decide, by decide, by decide⟩
          · exact ⟨599, 299, 2, by norm_num, by decide, by decide, by decide⟩
