import OMAReductions.R_oeis_a224794_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a224794_R1.H1 := by
  unfold OMA.R_oeis_a224794_R1.H1
  intro m hm hodd hcube
  interval_cases m
  · norm_num at hodd
  · exfalso
    exact hcube ⟨1, by norm_num⟩
  · norm_num at hodd
  · exact ⟨173, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨2459, 17, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨17, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨67, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨19, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨113497, 61, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨179, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨71, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨23, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨73, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨677, 11, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨25339, 37, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exfalso
    exact hcube ⟨3, by norm_num⟩
  · norm_num at hodd
  · exact ⟨74453, 53, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨29, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨79, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨31, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨1117, 13, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨191, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨83, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨193, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨25349, 37, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨37, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨1123, 13, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨197, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨89, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨41, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨3594557, 193, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨43, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨1129, 13, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨3461, 19, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨12227, 29, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨47, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨97, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨701, 11, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨647551, 109, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨3467, 19, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨101, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨53, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨103, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨1124087, 131, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨647557, 109, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨709, 11, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨107, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨59, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨109, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨61, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨113539, 61, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨6133, 23, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨113, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨223, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨1151, 13, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨67, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨1153, 13, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨227, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨12251, 29, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨71, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨12253, 29, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨73, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨194569, 73, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨233, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exfalso
    exact hcube ⟨5, by norm_num⟩
  · norm_num at hodd
  · exact ⟨18132409, 331, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨127, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨79, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨113557, 61, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨239, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨131, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨83, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨74509, 53, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨102761, 59, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨1171, 13, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨739, 11, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨137, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨89, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨139, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨743, 11, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨647593, 109, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨251, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨515231, 101, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨3511, 19, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨1181, 13, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨97, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨25411, 37, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨257, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨149, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨101, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨151, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨103, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨456427, 97, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨263, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨2549, 17, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨107, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨157, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨109, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨25423, 37, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨269, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨721547, 113, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨113, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨163, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨179057, 71, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨1201, 13, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨769, 11, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨167, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨277, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨12301, 29, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨773, 11, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨6998869, 241, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨281, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨173, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨283, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨25439, 37, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨127, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨1213, 13, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨6199, 23, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨179, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨131, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨181, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨6203, 23, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨25447, 37, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨293, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨2579, 17, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨137, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨1223, 13, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨139, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨25453, 37, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨3557, 19, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨191, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨3559, 19, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨193, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨797, 11, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨1231, 13, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨6217, 23, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨197, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨149, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨199, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨151, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨1237, 13, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨311, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨6324809, 233, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨313, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨25469, 37, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨157, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨25471, 37, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨317, 7, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨34607, 41, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨39901, 43, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨211, 5, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
  · exact ⟨163, 3, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hodd
