import A24TraceStates

namespace Erdos1052.Fifth73.Search.Evidence
set_option maxRecDepth 32768
set_option maxHeartbeats 0
theorem closed5769 : runUniform 16 state5769 []=true := by
  apply combine_pruned state5769 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed5227 : runUniform 17 state5227 []=true := by
  apply combine_pruned state5227 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed4491 : runUniform 16 state4491 []=true := by
  apply combine_pruned state4491 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3649 : runUniform 17 state3649 []=true := by
  apply combine_pruned state3649 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed3210 : runUniform 17 state3210 []=true := by
  apply combine_pruned state3210 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2334 : runUniform 17 state2334 []=true := by
  apply combine_pruned state2334 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2325 : runUniform 17 state2325 []=true := by
  apply combine_pruned state2325 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2312 : runUniform 17 state2312 []=true := by
  apply combine_pruned state2312 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2286 : runUniform 16 state2286 []=true := by
  apply combine_pruned state2286 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2276 : runUniform 17 state2276 []=true := by
  apply combine_pruned state2276 15 [(401, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state2276 401 2) []=true
      rw [show takeOrdered state2276 401 2=state2286 from rfl]
      exact closed2286

theorem closed2275 : runUniform 18 state2275 []=true := by
  apply combine_pruned state2275 16 [(109, 2),(149, 2),(181, 2),(229, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state2275 109 2) []=true
      rw [show takeOrdered state2275 109 2=state2276 from rfl]
      exact closed2276
    · change runUniform 17 (takeOrdered state2275 149 2) []=true
      rw [show takeOrdered state2275 149 2=state2312 from rfl]
      exact closed2312
    · change runUniform 17 (takeOrdered state2275 181 2) []=true
      rw [show takeOrdered state2275 181 2=state2325 from rfl]
      exact closed2325
    · change runUniform 17 (takeOrdered state2275 229 2) []=true
      rw [show takeOrdered state2275 229 2=state2334 from rfl]
      exact closed2334

theorem closed2231 : runUniform 17 state2231 []=true := by
  apply combine_pruned state2231 15 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2162 : runUniform 16 state2162 []=true := by
  apply combine_pruned state2162 14 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2160 : runUniform 17 state2160 []=true := by
  apply combine_pruned state2160 15 [(421, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,by simp⟩
    · change runUniform 16 (takeOrdered state2160 421 2) []=true
      rw [show takeOrdered state2160 421 2=state2162 from rfl]
      exact closed2162

theorem closed2153 : runUniform 18 state2153 []=true := by
  apply combine_pruned state2153 16 [(401, 2),(421, 2)]
  · decide +kernel
  · decide +kernel
  · simp only [List.forall_mem_cons]
    refine ⟨?_ ,?_ ,by simp⟩
    · change runUniform 17 (takeOrdered state2153 401 2) []=true
      rw [show takeOrdered state2153 401 2=state2160 from rfl]
      exact closed2160
    · change runUniform 17 (takeOrdered state2153 421 2) []=true
      rw [show takeOrdered state2153 421 2=state2231 from rfl]
      exact closed2231

theorem closed2152 : runUniform 19 state2152 [101]=true := by
  apply combine_small state2152 18 101 []
  · decide +kernel
  · intro _
    rw [show takeSmall state2152 101 2=state2153 from rfl]
    exact closed2153
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2152 101=state2275 from rfl]
    exact closed2275

theorem closed2142 : runUniform 18 state2142 []=true := by
  apply combine_pruned state2142 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2139 : runUniform 19 state2139 [101]=true := by
  apply combine_small state2139 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2139 101=state2142 from rfl]
    exact closed2142

theorem closed2138 : runUniform 20 state2138 [97,101]=true := by
  apply combine_small state2138 19 97 [101]
  · decide +kernel
  · simp [show testSmall state2138 97 2=false by decide +kernel]
  · intro _
    rw [show takeSmall state2138 97 4=state2139 from rfl]
    exact closed2139
  · rw [show skipSmall state2138 97=state2152 from rfl]
    exact closed2152

theorem closed2135 : runUniform 21 state2135 [89,97,101]=true := by
  apply combine_small state2135 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2135 89=state2138 from rfl]
    exact closed2138

theorem closed2125 : runUniform 18 state2125 []=true := by
  apply combine_pruned state2125 16 []
  · decide +kernel
  · decide +kernel
  · simp

theorem closed2122 : runUniform 19 state2122 [101]=true := by
  apply combine_small state2122 18 101 []
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2122 101=state2125 from rfl]
    exact closed2125

theorem closed2120 : runUniform 20 state2120 [97,101]=true := by
  apply combine_small state2120 19 97 [101]
  · decide +kernel
  · simp [show testSmall state2120 97 2=false by decide +kernel]
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2120 97=state2122 from rfl]
    exact closed2122

theorem closed2117 : runUniform 21 state2117 [89,97,101]=true := by
  apply combine_small state2117 20 89 [97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · rw [show skipSmall state2117 89=state2120 from rfl]
    exact closed2120

theorem closed2115 : runUniform 22 state2115 [61,89,97,101]=true := by
  apply combine_small state2115 21 61 [89,97,101]
  · decide +kernel
  · intro _
    apply earlyClose_sound
    decide +kernel
  · intro _
    rw [show takeSmall state2115 61 4=state2117 from rfl]
    exact closed2117
  · rw [show skipSmall state2115 61=state2135 from rfl]
    exact closed2135

theorem closed1825 : runUniform 16 state1825 []=true := by
  apply combine_pruned state1825 14 []
  · decide +kernel
  · decide +kernel
  · simp

end Erdos1052.Fifth73.Search.Evidence
