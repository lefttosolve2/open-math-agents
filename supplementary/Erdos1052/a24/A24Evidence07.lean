import A24TraceStates

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed5657 : runUniform 15 state5657 []=true := by
  apply combine_pruned state5657 13 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5655 : runUniform 16 state5655 []=true := by
  apply combine_pruned state5655 14 [(401, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 15 (takeOrdered state5655 401 2) []=true
      rw [show takeOrdered state5655 401 2=state5657 from rfl]
      exact closed5657

theorem closed3565 : runUniform 16 state3565 []=true := by
  apply combine_pruned state3565 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3474 : runUniform 16 state3474 []=true := by
  apply combine_pruned state3474 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3116 : runUniform 16 state3116 []=true := by
  apply combine_pruned state3116 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3114 : runUniform 17 state3114 []=true := by
  apply combine_pruned state3114 15 [(421, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state3114 421 2) []=true
      rw [show takeOrdered state3114 421 2=state3116 from rfl]
      exact closed3116

theorem closed1532 : runUniform 17 state1532 []=true := by
  apply combine_pruned state1532 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1472 : runUniform 17 state1472 []=true := by
  apply combine_pruned state1472 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1133 : runUniform 17 state1133 []=true := by
  apply combine_pruned state1133 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1126 : runUniform 17 state1126 []=true := by
  apply combine_pruned state1126 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1118 : runUniform 17 state1118 []=true := by
  apply combine_pruned state1118 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1106 : runUniform 17 state1106 []=true := by
  apply combine_pruned state1106 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1063 : runUniform 16 state1063 []=true := by
  apply combine_pruned state1063 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1060 : runUniform 17 state1060 []=true := by
  apply combine_pruned state1060 15 [(233, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state1060 233 2) []=true
      rw [show takeOrdered state1060 233 2=state1063 from rfl]
      exact closed1063

theorem closed1059 : runUniform 18 state1059 []=true := by
  apply combine_pruned state1059 16 [(109, 2),(149, 2),(181, 2),(229, 2),(233, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state1059 109 2) []=true
      rw [show takeOrdered state1059 109 2=state1060 from rfl]
      exact closed1060
    · change runUniform 17 (takeOrdered state1059 149 2) []=true
      rw [show takeOrdered state1059 149 2=state1106 from rfl]
      exact closed1106
    · change runUniform 17 (takeOrdered state1059 181 2) []=true
      rw [show takeOrdered state1059 181 2=state1118 from rfl]
      exact closed1118
    · change runUniform 17 (takeOrdered state1059 229 2) []=true
      rw [show takeOrdered state1059 229 2=state1126 from rfl]
      exact closed1126
    · change runUniform 17 (takeOrdered state1059 233 2) []=true
      rw [show takeOrdered state1059 233 2=state1133 from rfl]
      exact closed1133

theorem closed1049 : runUniform 18 state1049 []=true := by
  apply combine_pruned state1049 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed1007 : runUniform 17 state1007 []=true := by
  apply combine_pruned state1007 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed980 : runUniform 17 state980 []=true := by
  apply combine_pruned state980 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed974 : runUniform 18 state974 []=true := by
  apply combine_pruned state974 16 [(401, 2),(421, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state974 401 2) []=true
      rw [show takeOrdered state974 401 2=state980 from rfl]
      exact closed980
    · change runUniform 17 (takeOrdered state974 421 2) []=true
      rw [show takeOrdered state974 421 2=state1007 from rfl]
      exact closed1007

theorem closed973 : runUniform 19 state973 [101]=true := by
  apply combine_small state973 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state973 101 2=state974 from rfl]
    exact closed974
  · intro _
    rw [show takeSmall state973 101 4=state1049 from rfl]
    exact closed1049
  · rw [show skipSmall state973 101=state1059 from rfl]
    exact closed1059

end Erdos1052.Fifth73.Search.Evidence
