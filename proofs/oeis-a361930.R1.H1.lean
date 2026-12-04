import OMAReductions.R_oeis_a361930_R1

-- Step oeis-a361930.R1.H1
-- Credit: @walterreade

theorem OMA.solution : OMA.R_oeis_a361930_R1.H1 := by
  intro P hle hP h5
  interval_cases P
  · exact ⟨113, 13, 7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exact ⟨83, 11, 13, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exact ⟨2113, 19, 23, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exact ⟨691, 59, 29, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exact ⟨293, 61, 43, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exact ⟨3697, 151, 47, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exact ⟨419, 229, 61, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exact ⟨103, 47, 89, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exact ⟨239, 103, 97, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exact ⟨201823, 479, 113, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exact ⟨1013, 373, 139, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exact ⟨1291, 331, 149, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exact ⟨4129, 467, 167, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exact ⟨5393, 67, 199, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exact ⟨7883, 317, 229, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exact ⟨1201, 439, 239, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exact ⟨7529, 491, 271, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exact ⟨8923, 499, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exact ⟨2540563, 839, 293, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exact ⟨98207, 761, 337, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exact ⟨196033, 997, 359, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exact ⟨10667, 401, 397, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exact ⟨648133, 971, 443, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
  · exfalso; norm_num at hP
