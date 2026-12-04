import OMAReductions.R_oeis_a224794_R1

-- Credit: @dogaozden

open OMA.S_oeis_a224794 in
theorem OMA.R_oeis_a224794_R1.H1_holds : OMA.R_oeis_a224794_R1.H1 := by
  intro m hm
  interval_cases m
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ h; exact absurd ⟨1, by norm_num⟩ h
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨173, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨2459, 17, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨17, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨67, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨19, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨113497, 61, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨179, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨71, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨23, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨73, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨677, 11, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨25339, 37, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ h; exact absurd ⟨3, by norm_num⟩ h
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨74453, 53, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨29, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨79, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨31, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨1117, 13, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨191, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨83, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨193, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨25349, 37, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨37, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨1123, 13, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨197, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨89, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨41, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3594557, 193, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨43, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨1129, 13, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3461, 19, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨12227, 29, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨47, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨97, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨701, 11, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨647551, 109, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3467, 19, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨101, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨53, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨103, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨1124087, 131, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨647557, 109, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨709, 11, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨107, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨59, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨109, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨61, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨113539, 61, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨6133, 23, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨113, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨223, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨1151, 13, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨67, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨1153, 13, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨227, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨12251, 29, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨71, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨12253, 29, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨73, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨194569, 73, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨233, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ h; exact absurd ⟨5, by norm_num⟩ h
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨18132409, 331, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨127, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨79, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨113557, 61, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨239, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨131, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨83, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨74509, 53, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨102761, 59, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨1171, 13, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨739, 11, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨137, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨89, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨139, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨743, 11, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨647593, 109, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨251, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨515231, 101, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3511, 19, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨1181, 13, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨97, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨25411, 37, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨257, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨149, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨101, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨151, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨103, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨456427, 97, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨263, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨2549, 17, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨107, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨157, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨109, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨25423, 37, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨269, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨721547, 113, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨113, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨163, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨179057, 71, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨1201, 13, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨769, 11, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨167, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨277, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨12301, 29, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨773, 11, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨6998869, 241, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨281, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨173, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨283, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨25439, 37, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨127, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨1213, 13, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨6199, 23, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨179, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨131, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨181, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨6203, 23, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨25447, 37, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨293, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨2579, 17, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨137, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨1223, 13, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨139, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨25453, 37, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3557, 19, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨191, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨3559, 19, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨193, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨797, 11, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨1231, 13, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨6217, 23, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨197, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨149, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨199, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨151, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨1237, 13, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨311, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨6324809, 233, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨313, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨25469, 37, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨157, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨25471, 37, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨317, 7, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨34607, 41, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨39901, 43, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨211, 5, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
  · intro _ _; exact ⟨163, 3, by norm_num, by norm_num, by norm_num⟩
  · intro h; obtain ⟨j, hj⟩ := h; omega
