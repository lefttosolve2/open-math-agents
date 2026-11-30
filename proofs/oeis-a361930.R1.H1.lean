import OMAReductions.R_oeis_a361930_R1
import Mathlib

-- READY step oeis-a361930.R1.H1 | PR 124798 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a361930

set_option maxHeartbeats 8000000 in
theorem H1 : OMA.R_oeis_a361930_R1.H1 := by
  intro P hP hpr h5
  interval_cases P
  · exact ⟨613, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨2389, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨14629, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨28549, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨83227, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨130171, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨279707, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨707131, 5, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨923509, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨1873867, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨2825749, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨3418627, 7, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨4879669, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨7890347, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨12116707, 23, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨13843507, 47, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨20150467, 23, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨25411387, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact ⟨28398229, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨38949947, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨47458027, 13, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨62740267, 43, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact ⟨88529269, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)
  · exact absurd hpr (by norm_num)

end LB5a361930

theorem OMA.solution : OMA.R_oeis_a361930_R1.H1 := LB5a361930.H1
